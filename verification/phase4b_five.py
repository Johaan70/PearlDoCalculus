r"""Phase 4b, unit F1 (docs/design-phase4b.md, section "F1"): a targeted search on five observed
vertices for a counterexample to conjecture R_M (B14.9: `idcStarM` is complete), with decider m.
The search itself is B10's (verification/phase4b_four.py: `query`, the separation search, both B11
tests), run with five vertices; this file only chooses the queries, and changes one step (below).

Usage:
  python3 -I verification/phase4b_five.py verification shard K N OUT [--budget S] [--jobs J]
          [--round R] [--strata SPEC] [--exhaustive 0|1] [--e-units L] [--mem-mb M]
          [--start METHOD]
      Shard K of N, for S seconds (default 14400). First, if --exhaustive 1 (the default), its
      share (every N-th unit) of stratum E (--e-units L: only its first L, a test); then tasks of
      the sampled strata, in the cyclic order that SPEC gives (default
      T13:25,T22:64,O13:6,O22:17,A12:18,B14:1: 25 tasks of T13, 64 of T22, ..., then again; about
      44, 20, 10, 5, 5 and 15 % of the time; 'none': no sampled task), until the budget. A task
      draws 20 graphs and 20 queries on each. Its seed is 'F1|R|stratum|K|t' (R the round,
      default 1), so rounds and shards never repeat a draw. --mem-mb: each worker's address
      space (default 2500, 0 = none). Every task that starts ends and is counted, or is given up
      40 minutes after the budget; E's units start first, so E is complete unless the budget
      ends first (the merge says so).
  python3 -I verification/phase4b_five.py verification merge DIR [--shards N] [--summary F]
      Adds up the shards; exit 1 on an R suspect that neither B11 test explains, a clash, an
      error, a missing shard or a task with another decider than m.
  python3 -I verification/phase4b_five.py verification pilot OUT [--graphs G] [--until S]
      The local pilot of F1.4: G graphs per sampled stratum (default 32), 20 queries on each,
      one process, seeds 'F1|pilot|stratum|t'; then two units of stratum E on the chain with no
      bidirected edge and one on a chain with three; then the reduction check, on the pilot's own
      graphs. Appends one JSON line per task to OUT and skips the tasks already there, so it can
      be run again until done; stops starting tasks after S seconds (default 540).
  python3 -I verification/phase4b_five.py verification pilot-report OUT
      Sums up OUT.

The strata [the counts are verification/phase4b_f1_count.py's]. Every query is irreducible: it has
an event at every sink of G's DAG. A query without one only involves the ancestors of its events, a
graph on at most four vertices, which B10's runs searched [argued]. A "total order" graph has a
directed path through its five vertices; every suspect B10 found on four vertices (B11, the two
"B11 with gamma" suspects of the test run, B15, sample-2) lay on such a graph [checked, in
phase4b_b14.KNOWN and design-phase4b.md].
  T13  |gamma| = 1, |delta| = 3 (B11's and B15's form), total-order graphs
  T22  |gamma| = 2, |delta| = 2 (the form of the "B11 with gamma" suspects), total-order graphs
  O13, O22   the same forms on the other graphs
  A12  |gamma| = 1, |delta| = 2 (the one form of part A that can be residual: B9.5), all graphs
  B14  |gamma| = 1, |delta| = 4 (part B's five-event queries), all graphs
  E    exhaustive: forms (1, 3) and (2, 2) on the 56 graphs whose DAG is the chain
       0 -> 1 -> 2 -> 3 -> 4 and that have at most two bidirected edges (B11 lay on the
       four-vertex chain with none and with one bidirected edge): 840 units, 6 314 280 queries

The sampling rule. A sampled stratum's task draws a DAG with probability proportional to the
number of the stratum's queries on its graphs (exact, phase4b_f1_count), then one of its graphs
uniformly, then 20 queries on that graph, each by drawing gamma and delta uniformly (disjoint sets
of events of the form's sizes) and keeping it only if it is the least of its versions under label
swaps (`phase4b_four.least`) and irreducible. Each orbit has exactly one least member, so every
query of the stratum has the same chance per draw: a uniform sample, taken in clusters of 20 on a
graph.

The one change to B10's search: if the noise step (`noise_kind`) runs out of memory, the caches
are emptied and D12's witness search runs, as proposed in B10 ("Run #5's 8 queries out of
memory"); the step is counted ('noise step out of memory'). A query that runs out elsewhere is
listed as 'memory', as in B10.
"""
import itertools
import json
import multiprocessing
import os
import random
import resource
import sys
import time
import traceback
from collections import Counter

sys.path.insert(0, os.path.abspath(sys.argv[1]))
import phase4b_four as B  # noqa: E402
import phase4b_f1_count as FC  # noqa: E402

N_V = 5
CHAIN = tuple((i, i + 1) for i in range(N_V - 1))
E_MAX_BI = 2  # stratum E: the chain DAG with at most this many bidirected edges
FORM = {'T13': (1, 3), 'T22': (2, 2), 'O13': (1, 3), 'O22': (2, 2), 'A12': (1, 2), 'B14': (1, 4)}
DEFAULT_SPEC = 'T13:25,T22:64,O13:6,O22:17,A12:18,B14:1'  # about 44, 20, 10, 5, 5, 15 % of the time
GRAPHS_PER_TASK, PER_GRAPH = 20, 20
TABLE = None  # set in every process by setup(): the DAGs, their graphs and their weights


def setup(mb=0, decider='m'):
    """Run in every worker (and in the parent): five vertices and the decider in phase4b_four
    (a worker started by forkserver does not see the parent's globals, v4.432), the memory cap,
    the changed noise step, and the sampling table."""
    global TABLE
    B.n, B.PAIRS = N_V, list(itertools.combinations(range(N_V), 2))
    B.DECIDER = decider
    B.classify = classify
    if mb:
        resource.setrlimit(resource.RLIMIT_AS, (mb << 20, mb << 20))
    if TABLE is None:
        dags = FC.dag_classes(N_V)
        TABLE = {}
        for de, aut in sorted(dags.items()):
            irr = FC.irreducible(N_V, de)
            TABLE[de] = dict(bes=FC.bidirected_reps(N_V, aut), irr=irr,
                             total=FC.total_order(N_V, de), sinks=FC.sinks(N_V, de))


def classify(D, g, d, st, notes):
    """phase4b_four.classify, except that a MemoryError in the noise step goes on to D12's
    witness search."""
    best = None
    for A, Bm, _ in B.N.chains(D, g, d):
        try:
            r = B.N.find_rescue(A, Bm, g, d)
        except AssertionError as e:
            st['chains where fact (a) fails'] += 1
            notes.append(str(e))
            continue
        if r and (best is None or len(r[0]) < len(best[0])):
            best = r
        if best and len(best[0]) == 1:
            break
    if best:
        return f'rescue {len(best[0])}'
    try:
        kind = B.noise_kind(D, g, d)
    except MemoryError:
        B.forget()
        st['noise step out of memory'] += 1
        kind = None
    if kind:
        return kind
    w = B.O.find_witness(D, g, d, (g, d), random.Random(repr((D.G.pa, D.G.bi, g, d))))
    return w[0] if w else None


def pa_of(de):
    return tuple(tuple(a for a, b in de if b == v) for v in range(N_V))


def family(name):
    """The DAGs of a sampled stratum, with their weights (queries of the form, irreducible)."""
    form = FORM[name]
    out = []
    for de, t in TABLE.items():
        if (name[0] == 'T' and not t['total']) or (name[0] == 'O' and t['total']):
            continue
        w = len(t['bes']) * t['irr'][form]
        if w:
            out.append((de, w))
    return out


def irreducible_q(sinks, g, d):
    vs = {v for v, _, _ in g + d}
    return all(s in vs for s in sinks)


def draw(rng, ev, sinks, form):
    """One query of the form, uniform over the graph's irreducible queries up to label swaps."""
    a, b = form
    while True:
        g = rng.sample(ev, a)
        rest = [e for e in ev if e not in g]
        d = rng.sample(rest, b)
        g, d = sorted(g), sorted(d)
        if irreducible_q(sinks, g, d) and B.least(g, d):
            return g, d


def one_query(D, g, d, part, st, bad, edges):
    t0 = time.time()
    B.query(D, g, d, part, st, bad)
    dt = time.time() - t0
    st[f'{part} seconds'] += dt
    st[f'{part} queries, {edges} directed edges'] += 1
    st[f'{part} seconds, {edges} directed edges'] += dt
    st[f'{part} slowest query, seconds (max)'] = max(st[f'{part} slowest query, seconds (max)'], dt)


DRAWN = []  # the graphs sample_task drew in this process (the pilot's reduction check uses them)


def sample_task(name, seed, graphs=GRAPHS_PER_TASK, per=PER_GRAPH, dry=False):
    """A task of a sampled stratum; dry: only draw (the draws do not depend on the answers)."""
    rng, st, bad = random.Random(seed), Counter(), []
    fam = family(name)
    keys, weights = [de for de, _ in fam], [w for _, w in fam]
    B.forget()
    for _ in range(graphs):
        de = rng.choices(keys, weights)[0]
        be = rng.choice(TABLE[de]['bes'])
        D = B.O.Decider(B.P.ADMG(N_V, [list(p) for p in pa_of(de)], list(be)))
        ev = B.events(D.G)
        st[f'{name} graphs'] += 1
        DRAWN.append((de, be))
        for _ in range(per):
            g, d = draw(rng, ev, TABLE[de]['sinks'], FORM[name])
            if not dry:
                one_query(D, g, d, name, st, bad, len(de))
    return st, bad


def e_graphs():
    """Stratum E's graphs: the chain DAG, at most E_MAX_BI bidirected edges."""
    return [be for be in TABLE[CHAIN]['bes'] if len(be) <= E_MAX_BI]


def e_units(graphs=None):
    """The units (graph, index of an all-zero event) of E, or of the given chain graphs."""
    out = []
    for be in (e_graphs() if graphs is None else graphs):
        ev = B.events(B.P.ADMG(N_V, [list(p) for p in pa_of(CHAIN)], list(be)))
        out += [(be, i) for i, e in enumerate(ev) if B.zero(e)]
    return out


def e_task(unit):
    """Every irreducible query of forms (1, 3) and (2, 2) whose first event of gamma is the unit's
    (all-zero) event, up to label swaps (as phase4b_four.part_a)."""
    be, i = unit
    st, bad = Counter(), []
    D = B.O.Decider(B.P.ADMG(N_V, [list(p) for p in pa_of(CHAIN)], list(be)))
    ev, sinks = B.events(D.G), TABLE[CHAIN]['sinks']
    e = ev[i]
    rest = [x for x in ev if x != e]
    qs = itertools.chain((([e], list(d)) for d in itertools.combinations(rest, 3)),
                         (([e, f], list(d)) for f in ev[i + 1:]
                          for d in itertools.combinations([x for x in rest if x != f], 2)))
    for g, d in qs:
        if irreducible_q(sinks, g, d) and B.least(g, d):
            one_query(D, g, d, 'E', st, bad, len(CHAIN))
    st['units of E'] += 1
    return st, bad


def e_sample(be, seed, k):
    """k queries drawn uniformly from stratum E's queries on one of its graphs (for the pilot's
    cost estimate): the form by its number of queries there, then as `draw`."""
    rng, st, bad = random.Random(seed), Counter(), []
    D = B.O.Decider(B.P.ADMG(N_V, [list(p) for p in pa_of(CHAIN)], list(be)))
    ev, t = B.events(D.G), TABLE[CHAIN]
    forms = [(1, 3), (2, 2)]
    for _ in range(k):
        form = rng.choices(forms, [t['irr'][f] for f in forms])[0]
        g, d = draw(rng, ev, t['sinks'], form)
        one_query(D, g, d, f'E, {len(be)} bidirected edges', st, bad, len(CHAIN))
    return st, bad


def run(task):
    kind, arg = task
    try:
        st, bad = e_task(arg) if kind == 'E' else sample_task(kind, arg)
        st[f'tasks run with decider {B.DECIDER}'] += 1
        st[f'{kind} tasks'] += 1
        st['worker peak MiB (max)'] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss >> 10
        return st, bad
    except MemoryError:
        B.forget()
        return Counter({'tasks out of memory': 1}), [['memory', None, None, None, '', '',
                                                       repr(task)[:300]]]
    except Exception:
        return Counter({'errors': 1}), [['error', None, None, None, '', '', repr(task)[:300] + ' ' +
                                         traceback.format_exc()[-1500:]]]


def add(st, s):
    for k, v in s.items():
        st[k] = max(st[k], v) if k.endswith('(max)') else st[k] + v


def spec_cycle(spec):
    out = []
    if spec == 'none':
        return out
    for part in spec.split(','):
        name, w = part.split(':')
        assert name in FORM, f'unknown stratum {name}'
        out += [name] * int(w)
    return out


def shard(k, N_, out, opt):
    mem = int(opt.get('--mem-mb', 2500))
    setup(0, 'm')
    rnd = opt.get('--round', '1')
    cycle = spec_cycle(opt.get('--strata', DEFAULT_SPEC))
    mine = e_units()[k::N_] if opt.get('--exhaustive', '1') != '0' else []
    if '--e-units' in opt:
        mine = mine[:int(opt['--e-units'])]
    t0 = time.time()  # the budget counts from here, after the tables are built
    deadline = t0 + float(opt.get('--budget', 14400))

    def tasks():
        for u in mine:
            yield 'E', u
        count = Counter()
        while cycle:
            for name in cycle:
                yield name, f'F1|{rnd}|{name}|{k}|{count[name]}'
                count[name] += 1

    jobs = int(opt.get('--jobs', os.cpu_count() or 1))
    st, bad = Counter(), []
    todo, live, more = tasks(), set(), True
    ctx = multiprocessing.get_context(opt.get('--start') or None)
    st['start method: ' + ctx.get_start_method()] += 1
    with ctx.Pool(jobs, setup, (mem, 'm')) as pool:
        while (time.time() < deadline and more) or live:
            while more and len(live) < jobs + 2 and time.time() < deadline:
                task = next(todo, None)
                if task is None:
                    more = False
                    break
                live.add(pool.apply_async(run, (task,)))
            done = {r for r in live if r.ready()}
            live -= done
            for r in done:
                s, b = r.get()
                add(st, s)
                bad += b
            if not done:
                time.sleep(0.2)
            if time.time() > deadline + 2400:
                st['tasks given up'] += len(live)
                break
    st['E units in this shard'] = len(mine)
    with open(out, 'w', encoding='utf-8') as fh:
        json.dump({'shard': k, 'of': N_, 'round': rnd, 'strata': opt.get('--strata', DEFAULT_SPEC),
                   'seconds': round(time.time() - t0), 'decider': 'm', 'mem mb': mem,
                   'stats': st, 'list': bad}, fh)
    print(report(st, bad))
    return 0


def report(st, bad):
    lines = [f'{a}: {round(st[a], 3) if isinstance(st[a], float) else st[a]}' for a in sorted(st)]
    lines.append('')
    names = ['E'] + [f'E, {k} bidirected edges' for k in range(11)] + list(FORM)
    for name in names:
        q = st.get(f'{name} queries', 0)
        if q:
            sec = st.get(f'{name} seconds', 0)
            lines.append(f'{name}: {q} queries, {sec / q * 1000:.1f} ms a query; '
                         f'no suspect in {q} draws bounds the share of suspects in the stratum by '
                         f'3/{q} = {3 / q:.2e} (95%, if the draws were independent)')
    for tag, what in (('R', 'R SUSPECTS NOT EXPLAINED: nothing separates, both B11 tests say no'),
                      ('clash', 'CLASHES: separated, and identifiable by a B11 test'),
                      ('R, B11', 'R suspects explained by B11: identifiable'),
                      ('R, B11 with gamma', 'R suspects explained by B11 with gamma: identifiable'),
                      ("R'", "R' suspects: only D12's generators separate"),
                      ('fact (a)', 'fact (a) of B7.2 fails on some chain'), ('error', 'ERRORS'),
                      ('correlated', 'only correlated noise separates'),
                      ('memory', 'queries or tasks OUT OF MEMORY (not searched)'),
                      ('reduction', 'REDUCTION CHECK: the port answers otherwise without the sinks')):
        rows = sorted((b for b in bad if b[0] == tag), key=lambda b: len(str(b)))
        lines.append(f'{what}: {len(rows)}')
        for _, kind, pa, bi, g, d, pair in rows[:200 if tag in ('R', 'clash', "R'", 'memory') else 20]:
            lines.append(f'  {kind}: pa {pa} bi {bi} gamma {g} delta {d} line-5 pair {pair}')
    return '\n'.join(lines)


def merge(d, opt):
    data = []
    for f in sorted(f for f in os.listdir(d) if f.endswith('.json')):
        with open(os.path.join(d, f), encoding='utf-8') as fh:
            data.append(json.load(fh))
    st, bad = Counter(), [b for x in data for b in x['list']]
    for x in data:
        add(st, Counter(x['stats']))
    wrong = sum(v for k, v in st.items() if k.startswith('tasks run with decider ') and
                k != 'tasks run with decider m')
    text = report(st, bad)
    missing = int(opt.get('--shards', 0)) - len(data)
    e_short = st.get('E units in this shard', 0) - st.get('units of E', 0)
    fail = missing > 0 or wrong > 0 or e_short > 0 or \
        any(b[0] in ('R', 'clash', 'error') for b in bad)
    last = (f'F1: {len(data)} shards, rounds {sorted(set(x["round"] for x in data))}' +
            (f', {missing} MISSING' if missing > 0 else '') +
            (f', stratum E {st.get("units of E", 0)} of {st.get("E units in this shard", 0)} units'
             if st.get('E units in this shard', 0) else '') +
            (f', E INCOMPLETE ({e_short} units not done)' if e_short > 0 else '') +
            (f', {wrong} TASKS WITH ANOTHER DECIDER' if wrong else '') +
            (': LOOK AT THE SUSPECTS, CLASHES AND ERRORS' if fail else
             ': no R suspect that the B11 tests do not explain, no clash') +
            (f'; {sum(b[0] == "memory" for b in bad)} out of memory'
             if any(b[0] == 'memory' for b in bad) else ''))
    print(text)
    print(last)
    if '--summary' in opt:
        with open(opt['--summary'], 'a', encoding='utf-8') as fh:
            fh.write(f'**{last}**\n\n```\n{text}\n```\n')
    return 1 if fail else 0


# ------------------------------------------------------------------ the pilot (F1.4)


def reduction_check(rng, graphs, k=100):
    """The port on a reducible query against the same query on the graph without the sinks that
    carry no event (vertices renamed in order): the class of `decide_m` must agree. Draws k
    reducible queries of forms (1, 3) and (2, 2), uniformly, on the given graphs that have two or
    more sinks (in the pilot: the pilot's own graphs, so that no other graph is used)."""
    st, diffs = Counter(), []
    pool = sorted({(de, be) for de, be in graphs if len(TABLE[de]['sinks']) >= 2})
    st['reduction check: graphs'] = len(pool)
    while pool and st['reduction check: queries'] < k:
        de, be = rng.choice(pool)
        D = B.O.Decider(B.P.ADMG(N_V, [list(p) for p in pa_of(de)], list(be)))
        ev = B.events(D.G)
        g = rng.sample(ev, rng.choice((1, 2)))
        d = rng.sample([e for e in ev if e not in g], 4 - len(g))
        g, d = sorted(g), sorted(d)
        vs = {v for v, _, _ in g + d}
        gone = [s for s in TABLE[de]['sinks'] if s not in vs]
        if not gone or not B.least(g, d):
            continue
        keep = [v for v in range(N_V) if v not in gone]
        ren = {v: i for i, v in enumerate(keep)}
        pa2 = [[ren[p] for p in D.G.pa[v]] for v in keep]
        bi2 = [(ren[a], ren[b]) for a, b in D.G.bi if a in ren and b in ren]

        def mv(q):
            return sorted((ren[v], tuple((ren[u], y) for u, y in s), x) for v, s, x in q)
        D2 = B.O.Decider(B.P.ADMG(len(keep), pa2, bi2))
        a1, a2 = B.decide(D, g, d), B.decide(D2, mv(g), mv(d))
        c1 = 'YES' if a1[0] == 'YES' else a1[1]
        c2 = 'YES' if a2[0] == 'YES' else a2[1]
        st['reduction check: queries'] += 1
        st[f'reduction check: {c1}'] += 1
        if c1 != c2:
            st['reduction check: DIFFERENT'] += 1
            diffs.append(['reduction', f'{c1} on G, {c2} without the sinks', pa_of(de), list(be),
                          repr(g), repr(d), ''])
    return st, diffs


def pilot(out, opt):
    setup(int(opt.get('--mem-mb', 2400)), 'm')
    G = int(opt.get('--graphs', 32))
    stop = time.time() + float(opt.get('--until', 540))
    done = set()
    if os.path.exists(out):
        with open(out, encoding='utf-8') as fh:
            done = {json.loads(line)['task'] for line in fh}
    tasks = [(name, t) for t in range(G) for name in FORM]
    tasks += [('E', i) for i in range(2)] + [('E3', 1), ('reduction', 1)]
    units = e_units()
    three = e_units([be for be in TABLE[CHAIN]['bes'] if len(be) == 3])  # chains, 3 bidirected
    for name, t in tasks:
        key = f'{name}|{t}'
        if key in done:
            continue
        if time.time() > stop:
            print('stopped for this call; run again to go on')
            return 0
        t0 = time.time()
        if name == 'E':
            st, bad = run(('E', units[t]))
        elif name == 'E3':  # a whole unit there takes more than 10 minutes here: 400 draws instead
            st, bad = e_sample(random.Random('F1|pilot|E3').choice(three)[0], 'F1|pilot|E3|q', 400)
        elif name == 'reduction':
            DRAWN.clear()
            for n2, t2 in tasks:
                if n2 in FORM:
                    sample_task(n2, f'F1|pilot|{n2}|{t2}', graphs=1, dry=True)
            st, bad = reduction_check(random.Random('F1|pilot|reduction'), DRAWN)
            st['pilot graphs, sampled strata'] = len(set(DRAWN))
        else:
            st, bad = sample_task(name, f'F1|pilot|{name}|{t}', graphs=1)
        st['wall seconds'] = time.time() - t0
        st['process peak MiB (max)'] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss >> 10
        with open(out, 'a', encoding='utf-8') as fh:
            fh.write(json.dumps({'task': key, 'stats': st, 'list': bad}) + '\n')
        print(key, round(st['wall seconds'], 1), 's', flush=True)
    print('pilot complete')
    return 0


def pilot_report(out):
    st, bad = Counter(), []
    with open(out, encoding='utf-8') as fh:
        for line in fh:
            x = json.loads(line)
            add(st, Counter(x['stats']))
            bad += x['list']
    print(report(st, bad))
    return 1 if any(b[0] in ('R', 'clash', 'error', 'reduction') for b in bad) else 0


def main():
    args = sys.argv[2:]
    opt = {a: args[i + 1] for i, a in enumerate(args) if a.startswith('--')}
    if args[0] == 'shard':
        return shard(int(args[1]), int(args[2]), args[3], opt)
    if args[0] == 'merge':
        return merge(args[1], opt)
    if args[0] == 'pilot':
        return pilot(args[1], opt)
    if args[0] == 'pilot-report':
        return pilot_report(args[1])
    raise SystemExit(__doc__)


if __name__ == '__main__':
    sys.exit(main())
