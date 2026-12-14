r"""Phase 4b, unit B10 (docs/design-phase4b.md, section "B10"): a search for a counterexample to
conjectures R and R' on graphs with four observed vertices, in shards on GitHub Actions
(.github/workflows/four-vertices.yml, started by hand only).

Usage:
  python3 -I verification/phase4b_four.py verification shard K N OUT [--budget S] [--jobs J]
          [--units L] [--full 0] [--part-a 0] [--a4-order reverse] [--b-share F]
          [--decider m] [--mem-mb M] [--start METHOD]
      Shard K of N. Part A: its share of the full corpus; then, until S seconds are used up
      (default 14400), part A4 on the same units in random order, then part B: samples.
      --units L: only the first L units (a test). --full 0: no part A or A4. --jobs J:
      processes (default: the number of CPUs). --part-a 0: no part A. --a4-order reverse:
      part A4 takes the same order from its end, so that it reaches the units a run with the
      default order did not (checked by merge --previous). --b-share F: the last fraction F of
      the budget (0 to 1, default 0) is kept for part B; no task of part A or A4 starts then.
      --decider m: search with idcStarM (unit B14, phase4b_b14.decide_m) instead of idcStarA (the
      oracle's `decide`, the default 'a'), in the search and in the B11 tests. --mem-mb M: each
      worker process may use at most M MiB of address space (default 2500; 0 = no cap); a query
      that runs out is listed as 'memory' (not searched), the worker's caches are emptied, and
      the search goes on (v4.431, after shard 7 of the second run was lost). --start METHOD:
      the start method of the worker processes (fork, forkserver or spawn; default Python's);
      every worker sets the decider itself, so the answer does not depend on it (v4.432).
  python3 -I verification/phase4b_four.py verification merge DIR [--shards N] [--summary F]
          [--previous PDIR]
      Adds up the shards' results and lists the suspects. Exit 1 if there is an R suspect that
      neither B11 test explains, a clash, an error, fewer than N shard files, or a task whose
      worker searched with another decider than its shard asked for (or a shard file from
      before v4.432, which cannot show it). --previous
      PDIR: the shard files of an earlier run with the other A4 order; exit 1 unless, in every
      shard, the units part A4 reached in the two runs are disjoint.
  python3 -I verification/phase4b_four.py verification query PA BI GAMMA DELTA [--decider m]
      One query, as a suspect is printed: what the search finds for its line-5 pair.

Part A: every ADMG with four observed vertices, up to renaming (1 567), and on it every query of
two or three events, gamma and delta nonempty, at most two subscript vertices per event, labels
in {0, 1}, up to swapping the two labels at a vertex. A unit is a graph and a first event of
gamma. Part A4: on the same units, every query of four events with gamma one event and delta
three (the shape of B11's query); it does not fit in one run, and the units it reaches are a
uniform sample, since each shard takes its units in random order. Part B: random queries of four or five events. Three in four are `linked`: a path of two
or three bidirected edges a - b - c (- d) whose nonadjacent vertices share no latent; gamma is
one event at a descendant of a, and delta has an event at a descendant of each inner vertex
(so that the path can be open given delta) and one or two at descendants of the last.

For each query: `decide` (phase4b_oracle, idcStarA's port; with --decider m, idcStarM's port,
phase4b_b14). Only the residual queries in case D matter: the others are decided by theorems
(case J by lemma J). For case D, in this order, on the line-5 pair, until something separates:
  rescue 1, rescue 2   a joint rescue (lemma B8.4) at one vertex, or at two vertices that
                       share a latent (phase4b_dopen.find_rescue);
  noise                the chain models with independent generic noise: Delta != 0;
  correlated           the same with noise correlated through latents of G (lemma B8.2);
  W1, W1+, W3, W4      D12's witness search (phase4b_oracle.find_witness).
The first three lines are the chain models, so a query that only the last one separates is a
suspect for R' ("R'"); one that nothing separates is a suspect for R ("R"). A suspect is not
a counterexample: the search is random. All arithmetic is exact, so whatever separates is a
proof for that query, by lemmas B8.2 and B8.4 (their P* agreement is not recomputed here).
Fact (a) of B7.2 is checked on every chain that is tried; where it fails, the query is listed
("fact (a)").

B11's mechanism, on every case-D query (`b11`): make-cg's merges on every variable of G, given
delta, give the variables equal wherever delta holds (composition and exclusion, with the
values delta forces). If delta forces gamma's labels, or gamma rewritten with such variables
gets YES from `decide` (on the query, else on its line-5 pair), the query is identifiable
(idcStarA is sound). If not, `b11_gamma` tries the same with gamma's own events: one event of
gamma is rewritten with the merges given delta and the rest of gamma, which is kept. An R
suspect so explained is listed apart ("R, B11", "R, B11 with gamma"); a separated query that
either explains is a "clash", which means a bug.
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
from ast import literal_eval
from collections import Counter

sys.path.insert(0, os.path.abspath(sys.argv[1]))
import phase4b_dopen as N  # noqa: E402

O, RC = N.O, N.RC
P, n = O.P, 4
PAIRS = list(itertools.combinations(range(n), 2))
DECIDER = 'a'  # 'a': idcStarA (the oracle's decide); 'm': idcStarM (phase4b_b14); set by shard()
# in the parent and by init_worker in every worker. A worker that is not forked from the parent
# (Python 3.14's default start method on Linux is forkserver) imports this file afresh and would
# see 'a': run #5 of four-vertices.yml searched with idcStarA although it asked for m (v4.432).


def decide(D, g, d):
    """The procedure searched with: (verdict, how, pair, moves)."""
    if DECIDER == 'm':
        import phase4b_b14 as M
        return M.decide_m(D, g, d)
    return D.decide(g, d)


def init_worker(mb, decider):
    """Run in each worker: set the decider (a worker started by forkserver or spawn does not
    inherit the parent's globals), and cap its address space, so that a query that grows
    without bound raises MemoryError instead of starving the runner."""
    global DECIDER
    DECIDER = decider
    if mb:
        resource.setrlimit(resource.RLIMIT_AS, (mb << 20, mb << 20))


def forget():
    """Empty the caches a worker keeps between queries (after a MemoryError, and before each
    part B task)."""
    N.DEC.clear()
    if 'phase4b_b14' in sys.modules:
        sys.modules['phase4b_b14'].DEC.clear()


def graphs():
    """One (pa, bi) per class of ADMGs on four vertices, up to renaming."""
    out = set()
    subs = [[e for i, e in enumerate(PAIRS) if m >> i & 1] for m in range(64)]
    perms = list(itertools.permutations(range(n)))
    for de in subs:
        ok = [p for p in perms if all(p[a] < p[b] for a, b in de)]
        for be in subs:
            out.add(min((tuple(sorted((p[a], p[b]) for a, b in de)),
                         tuple(sorted(tuple(sorted((p[a], p[b]))) for a, b in be)))
                        for p in ok))
    return [(tuple(tuple(a for a, b in de if b == v) for v in range(n)), list(be))
            for de, be in sorted(out)]


def events(G):
    evs = set()
    for v in range(n):
        others = [u for u in range(n) if u != v]
        for k in range(3):
            for X in itertools.combinations(others, k):
                for xs in itertools.product((0, 1), repeat=k):
                    for x in (0, 1):
                        evs.add((v, P.minimize(G, v, tuple(zip(X, xs))), x))
    return sorted(evs)


def flip(q, f):
    return sorted((v, tuple((u, y ^ f[u]) for u, y in s), x ^ f[v]) for v, s, x in q)


def least(g, d):
    """Is (g, d) the least of its versions under swapping the labels at vertices?"""
    return all((flip(g, f), flip(d, f)) >= (g, d)
               for f in itertools.product((0, 1), repeat=n) if any(f))


def zero(e):
    return e[2] == 0 and all(y == 0 for _, y in e[1])


# ------------------------------------------------------------------ one query


def relevant(G, q):
    """The bidirected edges with both ends among the ancestors of the query's vertices."""
    need = set(v for v, _, _ in q)
    for v in reversed(range(n)):
        if v in need:
            need |= set(G.pa[v])
    return [e for e in G.bi if set(e) <= need]


def noise_kind(D, g, d):
    """'noise' or 'correlated' if generic noise separates some chain pair, else None."""
    edges = relevant(D.G, g + d)
    tries = [('noise', 'laws', (), 1, 9)] + [('correlated', m, E, c, s) for m, E, c, s in
                                             [('laws', tuple(edges), 1, 9),
                                              ('laws', tuple(edges), 2, 99),
                                              ('args', tuple(edges), 2, 99)] if E]
    for kind, mode, E, comps, size in tries:
        for A, B, _ in N.chains(D, g, d):
            if N.separates(*[N.noisy(M, mode, size, E, comps, size) for M in (A, B)], g, d):
                return kind
    return None


def classify(D, g, d, st, notes):
    """What separates the case-D pair (g, d)."""
    best = None
    for A, B, _ in N.chains(D, g, d):
        try:
            r = N.find_rescue(A, B, g, d)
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
    kind = noise_kind(D, g, d)
    if kind:
        return kind
    w = O.find_witness(D, g, d, (g, d), random.Random(repr((D.G.pa, D.G.bi, g, d))))
    return w[0] if w else None


def merged_classes(G, d):
    """make-cg's merges (SP08, Lemma 24) on every variable (v, s) of G, given delta: two
    copies of a vertex are merged when each parent is fixed to, observed (by a class that
    delta fixes) to be, or merged into the same thing. Merged variables are equal wherever
    delta holds. Returns (variables, find, value), value[class] the label delta forces; None
    if delta forces two labels on one class."""
    U = set()
    for v in range(G.n):
        others = [u for u in range(G.n) if u != v]
        for k in range(G.n):
            for X in itertools.combinations(others, k):
                for xs in itertools.product((0, 1), repeat=k):
                    U.add((v, P.minimize(G, v, tuple(zip(X, xs)))))
    up, value = {u: u for u in U}, {}

    def find(u):
        while up[u] != u:
            u = up[u]
        return u
    for v, s, x in d:
        if value.setdefault(find((v, s)), x) != x:
            return None

    def key(w, s):
        sd = dict(s)
        return tuple(sd[p] if p in sd else value.get(c, ('c', c))
                     for p in G.pa[w] for c in [None if p in sd else find((p, P.minimize(G, p, s)))])
    changed = True
    while changed:
        changed, first = False, {}
        for u in sorted(U):
            a, b = find(first.setdefault((u[0], key(*u)), u)), find(u)
            if a != b:
                if a in value and b in value and value[a] != value[b]:
                    return None
                up[b], changed = a, True
                if b in value:
                    value[a] = value.pop(b)
    return U, find, value


def b11(D, g, d, cap=64):
    """B11's mechanism: delta forces values that, by composition (the merges), give gamma's
    variables other subscripts. Returns how, if some rewriting gamma' has P(gamma | delta) =
    P(gamma' | delta) and decide says YES on (gamma', delta) (sound, as idcStarA is), or
    delta forces gamma's labels (P = 0 or 1); else None."""
    g, d = O.R.norm(D.G, g), O.R.norm(D.G, d)
    m = d is not None and merged_classes(D.G, d)
    if not m:
        return 'delta impossible'
    if g is None:
        return 'forced'
    U, find, value = m
    cls = [find((v, s)) for v, s, _ in g]
    if all(c in value for c in cls):
        return 'forced'
    opts = [[(v, s)] + sorted((u for u in U if find(u) == c and u != (v, s)),
                              key=lambda u: (-len(u[1]), u)) for (v, s, _), c in zip(g, cls)]
    for choice in itertools.islice(itertools.product(*opts), 1, cap + 1):
        g2 = sorted(set((v, s, x) for (v, s), (_, _, x) in zip(choice, g)))
        if decide(D, g2, d)[0] == 'YES':
            return repr(g2)
    return None


def b11_gamma(D, g, d, cap=64):
    """B11's mechanism with gamma's own events: one event e of gamma is rewritten with the
    merges given delta and the rest of gamma. The rest is kept in gamma', so gamma' and delta
    is the same event as gamma and delta. Returns how, as `b11`, or None."""
    g, d = O.R.norm(D.G, g), O.R.norm(D.G, d)
    if g is None or d is None:
        return None  # b11 has decided these
    g = sorted(set(g))
    for i, (v, s, x) in enumerate(g):
        rest = g[:i] + g[i + 1:]
        m = merged_classes(D.G, rest + d)
        if not m:
            return 'gamma and delta impossible'
        U, find, value = m
        c = find((v, s))
        if c in value and value[c] != x:
            return 'gamma and delta impossible'
        tries = [rest] if c in value else [
            sorted(set(rest + [(*u, x)])) for u in
            sorted((u for u in U if find(u) == c and u != (v, s)), key=lambda u: (-len(u[1]), u))]
        for g2 in tries[:cap]:
            if not g2:
                return 'forced'
            if decide(D, g2, d)[0] == 'YES':
                return repr(g2)
    return None


def query(D, g, d, part, st, bad):
    st[part + ' queries'] += 1
    try:
        query1(D, g, d, part, st, bad)
    except MemoryError:
        D.memo.clear()
        forget()
        st[part + ' queries out of memory'] += 1
        bad.append(['memory', None, [list(x) for x in D.G.pa], D.G.bi, repr(g), repr(d), ''])


def query1(D, g, d, part, st, bad):
    _, how, pair, _ = decide(D, g, d)
    if how != 'residual':
        return
    st[part + ' residual'] += 1
    case, chains, facts = RC.case_of(D, *pair)
    st['Lean facts fail on some chain'] += not facts
    if case != 'D':
        return
    st[part + ' case D'] += 1
    st[part + ' case D, no chain built'] += chains == 0
    notes, t0 = [], time.time()
    kind = classify(D, *pair, st, notes)
    hb, how = None, ''
    for test, name in ((b11, 'B11'), (b11_gamma, 'B11 with gamma')):
        hb = test(D, g, d)
        if hb is None and list(pair) != [g, d]:
            hb = test(D, *pair)
            hb = hb and 'on the line-5 pair: ' + hb
        if hb:
            how = name
            break
    st[f'{part} case D: {kind}' + (f', {how} says YES' if hb else '')] += 1
    st['seconds on case D'] += round(time.time() - t0, 3)
    row = [[list(x) for x in D.G.pa], D.G.bi, repr(g), repr(d), repr(pair)]
    if kind is None:
        bad.append(['R', None, *row] if hb is None else [f'R, {how}', f'{how} {hb}', *row])
    elif hb:  # a witness, and a YES: one of the two is wrong
        bad.append(['clash', f'{kind}; {how} {hb}', *row])
    elif kind not in ('rescue 1', 'rescue 2', 'noise'):
        bad.append(['correlated' if kind == 'correlated' else "R'", kind, *row])
    if notes:
        bad.append(['fact (a)', kind, [list(x) for x in D.G.pa], D.G.bi, repr(g), repr(d),
                    repr(pair) + ' ' + notes[0]])


# ------------------------------------------------------------------ the two parts


def part_a(unit, part='A'):
    (pa, bi), i = unit
    D = O.Decider(P.ADMG(n, [list(p) for p in pa], bi))
    ev, st, bad = events(D.G), Counter(), []
    e = ev[i]
    rest = [x for x in ev if x != e]
    qs = ((([e], list(d)) for k in (1, 2) for d in itertools.combinations(rest, k)),
          (([e, f], [x]) for f in ev[i + 1:] for x in rest if x != f))
    if part == 'A4':
        qs = [([e], list(d)) for d in itertools.combinations(rest, 3)],
    for g, d in itertools.chain(*qs):
        if least(g, d):
            query(D, g, d, part, st, bad)
    st[f'units of part {part}'] += 1
    return st, bad


def linked_paths(G):
    """Paths of 2 or 3 bidirected edges with no other edge between their vertices."""
    has = [[(min(a, b), max(a, b)) in G.bi for b in range(n)] for a in range(n)]
    return [p for k in (3, 4) for p in itertools.permutations(range(n), k)
            if all(has[p[i]][p[j]] == (j == i + 1) for i in range(k) for j in range(i + 1, k))]


def part_b(arg):
    seed, count, GS = arg
    rng, st, bad = random.Random(f'B10|{seed}'), Counter(), []
    forget()
    while count:
        pa, bi = rng.choice(GS)
        D = N.decider(pa, bi)
        ev, paths = events(D.G), linked_paths(D.G)
        for _ in range(min(20, count)):
            count -= 1
            if rng.random() < 0.75 and paths:
                p = rng.choice(paths)

                def at(v):
                    below = {v}
                    for w in range(n):
                        if below & set(D.G.pa[w]):
                            below.add(w)
                    return rng.choice([e for e in ev if e[0] in below])
                g = [at(p[0])]
                d = [at(v) for v in p[1:-1]] + [at(p[-1]) for _ in range(rng.choice((1, 2, 2)))]
                part = 'B linked'
            else:
                k = rng.choice((1, 1, 2))
                g, d = rng.sample(ev, k), rng.sample(ev, 4 - k)
                part = 'B other'
            g, d = sorted(set(g)), sorted(set(d))
            st[f'B queries of {len(g) + len(d)} events'] += 1
            query(D, g, d, part, st, bad)
    return st, bad


def run(task):
    part, arg = task
    try:
        st, bad = part_b(arg) if part == 'B' else part_a(arg, part)
        st[f'tasks run with decider {DECIDER}'] += 1  # checked by merge against the shard's
        return st, bad
    except MemoryError:  # outside a query: the task is lost, and reported
        forget()
        return Counter({'tasks out of memory': 1}), [['memory', None, None, None, '', '',
                                                       repr(arg)[:300]]]
    except Exception:  # an error is reported, and the search goes on
        return Counter({'errors': 1}), [['error', None, None, None, '', '', repr(arg)[:300] + ' ' +
                                         traceback.format_exc()[-1500:]]]


def shard(k, N_, out, opt):
    global DECIDER
    t0, GS = time.time(), graphs()
    DECIDER = opt.get('--decider', 'a')
    assert DECIDER in ('a', 'm'), '--decider must be a or m'
    mem = int(opt.get('--mem-mb', 2500))
    deadline = t0 + float(opt.get('--budget', 14400))
    share = float(opt.get('--b-share', 0))
    assert 0 <= share <= 1, '--b-share must be between 0 and 1'
    switch = deadline - share * (deadline - t0)  # no task of part A or A4 starts after this
    reverse = opt.get('--a4-order', 'forward') == 'reverse'
    assert opt.get('--a4-order', 'forward') in ('forward', 'reverse')
    units = []
    if opt.get('--full', '1') != '0':
        for pa, bi in GS:
            ev = events(P.ADMG(n, [list(p) for p in pa], bi))
            units += [((pa, bi), i) for i, e in enumerate(ev) if zero(e)]
    mine = units[k::N_]
    random.Random(k).shuffle(mine)  # so that a cut at the deadline takes no class of graphs
    if '--units' in opt:
        mine = mine[:int(opt['--units'])]
    st, bad = Counter(), []

    def tasks():
        if opt.get('--part-a', '1') != '0':
            for u in mine:
                if time.time() >= switch:
                    break
                yield 'A', u
        order = random.Random(f'A4|{k}').sample(mine, len(mine))
        for u in (order[::-1] if reverse else order):
            if time.time() >= switch:
                break
            yield 'A4', u
        for j in itertools.count():
            yield 'B', (f'{k}|{j}', 400, GS)

    jobs = int(opt.get('--jobs', os.cpu_count() or 1))
    todo, live = tasks(), set()
    ctx = multiprocessing.get_context(opt.get('--start') or None)
    st['start method: ' + ctx.get_start_method()] += 1
    with ctx.Pool(jobs, init_worker, (mem, DECIDER)) as pool:
        while time.time() < deadline or live:
            while len(live) < jobs + 2 and time.time() < deadline:
                live.add(pool.apply_async(run, (next(todo),)))
            done = {r for r in live if r.ready()}
            live -= done
            for r in done:
                s, b = r.get()
                st.update(s)
                bad += b
            if not done:
                time.sleep(0.2)
            if time.time() > deadline + 2400:  # a task that does not end is given up
                st['tasks given up'] += len(live)
                break
    with open(out, 'w', encoding='utf-8') as fh:
        json.dump({'shard': k, 'of': N_, 'units': len(mine), 'seconds': round(time.time() - t0),
                   'a4 order': 'reverse' if reverse else 'forward', 'decider': DECIDER,
                   'mem mb': mem, 'stats': st, 'list': bad}, fh)
    report([st], bad, len(mine))
    return 0


def report(stats, bad, units):
    st = sum(stats, Counter())
    lines = [f'part A: {st["units of part A"]} of {units} units done',
             f'part A4: {st["units of part A4"]} of {units} units done', '']
    lines += [f'{a}: {round(st[a])}' for a in sorted(st)] + ['']
    for tag, what in (('R', 'R SUSPECTS NOT EXPLAINED: nothing separates, both B11 tests say no'),
                      ('clash', 'CLASHES: separated, and identifiable by a B11 test'),
                      ('R, B11', 'R suspects explained by B11: identifiable'),
                      ('R, B11 with gamma', 'R suspects explained by B11 with gamma: identifiable'),
                      ("R'", "R' suspects: only D12's generators separate"),
                      ('fact (a)', 'fact (a) of B7.2 fails on some chain'), ('error', 'ERRORS'),
                      ('correlated', 'only correlated noise separates'),
                      ('memory', 'queries or tasks OUT OF MEMORY (not searched)')):
        rows = sorted((b for b in bad if b[0] == tag), key=lambda b: len(str(b)))
        lines.append(f'{what}: {len(rows)}')
        for _, kind, pa, bi, g, d, pair in rows[:200 if tag in ('R', 'clash', "R'", 'memory') else 20]:
            lines.append(f'  {kind}: pa {pa} bi {bi} gamma {g} delta {d} line-5 pair {pair}')
    text = '\n'.join(lines)
    print(text, flush=True)
    return text


def merge(d, opt):
    data = []
    for f in sorted(f for f in os.listdir(d) if f.endswith('.json')):
        with open(os.path.join(d, f), encoding='utf-8') as fh:
            data.append(json.load(fh))
    bad = [b for x in data for b in x['list']]
    text = report([Counter(x['stats']) for x in data], bad, sum(x['units'] for x in data))
    deciders = sorted(set(x.get('decider', 'a') for x in data))
    # every task records the decider its worker ran with (v4.432); files from before have none
    wrong = sum(v for x in data for k, v in x['stats'].items()
                if k.startswith('tasks run with decider ') and k != 'tasks run with decider ' +
                x.get('decider', 'a'))
    unchecked = sum(not any(k.startswith('tasks run with decider ') for k in x['stats'])
                    for x in data)
    text = (f'decider: {", ".join(deciders)} (a = idcStarA, m = idcStarM); tasks whose worker '
            f'used another decider: {wrong}' + (f'; shard files without the check: {unchecked}'
                                                if unchecked else '') + '\n' + text)
    print(text.split('\n')[0])
    missing = int(opt.get('--shards', 0)) - len(data)
    fail = missing > 0 or wrong > 0 or unchecked > 0 or \
        any(b[0] in ('R', 'clash', 'error') for b in bad)
    ok = True
    if '--previous' in opt:
        ok, text2 = previous(data, opt['--previous'])
        print(text2)
        text += '\n\n' + text2
    last = f'B10: {len(data)} shards' + (f', {missing} MISSING' if missing > 0 else '') + \
        (f', {wrong} TASKS WITH ANOTHER DECIDER' if wrong else '') + \
        (f', {unchecked} SHARDS WITHOUT THE DECIDER CHECK' if unchecked else '') + \
        (': LOOK AT THE SUSPECTS, CLASHES AND ERRORS' if fail else
         ': no R suspect that the B11 tests do not explain, no clash') + \
        (f'; {sum(b[0] == "memory" for b in bad)} out of memory' if any(b[0] == 'memory' for b in bad)
         else '') + \
        ('' if ok else '; PART A4 NOT SHOWN DISJOINT FROM THE PREVIOUS RUN')
    fail = fail or not ok
    print(last)
    if '--summary' in opt:
        with open(opt['--summary'], 'a', encoding='utf-8') as fh:
            fh.write(f'**{last}**\n\n```\n{text}\n```\n')
    return 1 if fail else 0


def previous(data, pdir):
    """Part A4 takes the units of a shard in one fixed order (forward) or from its end (reverse).
    Tasks start in order, and a task that started either ends and is counted, or is given up, so
    the units a run reached lie in the first `done + given up` of its order. Two runs with opposite
    orders reached disjoint sets of units in a shard if those two numbers add up to at most the
    shard's units."""
    old = {}
    for f in sorted(f for f in os.listdir(pdir) if f.endswith('.json')):
        with open(os.path.join(pdir, f), encoding='utf-8') as fh:
            x = json.load(fh)
        old[x['shard']] = x
    lines, ok = [], True
    for x in sorted(data, key=lambda x: x['shard']):
        y = old.get(x['shard'])
        reach = lambda z: z['stats'].get('units of part A4', 0) + z['stats'].get('tasks given up', 0)
        if y is None or y['of'] != x['of'] or y['units'] != x['units'] or \
                y.get('a4 order', 'forward') == x.get('a4 order', 'forward'):
            ok = False
            lines.append(f'shard {x["shard"]}: NOT COMPARABLE with the previous run')
            continue
        a, b = reach(y), reach(x)
        ok = ok and a + b <= x['units']
        lines.append(f'shard {x["shard"]}: part A4 reached at most {a} (previous) + {b} (this run) '
                     f'of {x["units"]} units: ' + ('disjoint' if a + b <= x['units'] else 'MAY OVERLAP'))
    head = ('part A4: DISJOINT from the previous run in every shard' if ok else
            'part A4: NOT SHOWN DISJOINT from the previous run')
    return ok, '\n'.join([head] + lines)


def main():
    args = sys.argv[2:]
    opt = {a: args[i + 1] for i, a in enumerate(args) if a.startswith('--')}
    if args[0] == 'shard':
        return shard(int(args[1]), int(args[2]), args[3], opt)
    if args[0] == 'merge':
        return merge(args[1], opt)
    global DECIDER
    DECIDER = opt.get('--decider', 'a')
    pa, bi, g, d = map(literal_eval, args[1:5])
    D, st = O.Decider(P.ADMG(len(pa), [list(p) for p in pa], bi)), Counter()
    v, how, pair, _ = decide(D, g, d)
    print(v, how, pair, RC.case_of(D, *pair) if how == 'residual' else '')
    if how == 'residual':
        print('separated by:', classify(D, *pair, st, []), dict(st))
        for test in (b11, b11_gamma):
            print(test.__name__, test(D, g, d), '| on the line-5 pair:', test(D, *pair))
    return 0


if __name__ == '__main__':
    sys.exit(main())
