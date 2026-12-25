r"""Phase 4b, unit B9.6 (docs/design-b9.md, section 12): case D-open on four observed vertices,
counted exhaustively, and the D-open queries without a witness of D12's search settled.

Usage:
  python3 -I verification/phase4b_b96.py verification count OUT [--jobs J] [--seconds S]
      The units of B10's part A (a graph class and its first event of gamma), in order, one JSON
      line per unit appended to OUT (a line may also cover a whole graph). Resumable: a unit
      already in OUT is skipped. No new unit is started after S seconds (default 420), so that a
      call ends within ten minutes. J processes (default 2), each capped at 1 100 MiB.
  python3 -I verification/phase4b_b96.py verification report OUT [SETTLED]
      The counts on the graphs OUT covers completely, the arc-free D-open queries by shape (both
      readings, below), and the list of D-open queries for which D12's witness search finds
      nothing at budget 4; with SETTLED, step 2's results. Exit 1 if OUT does not cover every
      graph, or a settled query is left a candidate.
  python3 -I verification/phase4b_b96.py verification settle OUT SETTLED [--seconds S] [--jobs J]
      For each D-open query without a witness: idcStarM (phase4b_b14.decide_m), and on a residual
      NO of idcStarM B10's own search (phase4b_four.classify and the B11 tests, decider m), one
      JSON line per query appended to SETTLED (resumable, as count). J worker processes (default
      1, the server's rule since unit H1; the 56 of v5.3 ran with 2).
The recorded output is phase4b_b96_output.txt.

The corpus is B10's part A (docs/design-phase4b.md, section "B10"; the queries `phase4b_four.part_a`
enumerates): the 1 567 ADMGs on four observed vertices up to renaming (`phase4b_four.graphs`), on
each every query of two or three events, gamma and delta nonempty, labels in {0, 1}, at most two
subscript vertices per event, gamma's first event with all labels 0, one query per orbit under
swapping the two labels at vertices (`phase4b_four.least`). The enumeration is part A's own: this
script walks the same units in the same way, and the queries are the 12 031 508 that runs #3 and
#6 of four-vertices.yml counted.

Case D-open, as defined in docs/design-phase4b.md, section B5.5, and computed by
`phase4b_r_cases`, with D12's decision procedure (idcStarA's port, `Decider.decide`, test T1):
  * the query is residual: decide says NO, 'residual';
  * its line-5 pair is in case D: no chain model of a failed Definition 6 pair of the joint keeps
    delta' possible with c = false (`phase4b_r_cases.case_of` gives 'D');
  * the chain models with noise 1/1000 of the failed pairs of the joint and of delta' are no
    witness (`phase4b_r_cases.noisy_chain_witness` gives None).
For each D-open query, D12's witness search `phase4b_oracle.find_witness` is run on its line-5
pair at its default budget 4, with the seed `phase4b_four.classify` uses (the repr of the graph's
parents and bidirected edges and the pair), so that the result does not depend on the order of the
run.

An arc is a bidirected edge. Two readings of an arc-free D-open query are counted: its graph has
no arc; or every chain of its joint runs without a latent, so that H of section B8.1 has no arc.
On all 1 567 classes only the second occurs (unit H1): none of the 31 graphs without an arc has a
D-open query (there H = G, and on D12 a NO of idcStarA on H always came with a noisy-chain witness,
B8.1's converse, checked there and not proved).

Coverage by run #6 of four-vertices.yml (decider m, part A complete on all 16 056 units): every
query here is a part-A query of the same enumeration, so run #6 decided it with idcStarM and, on a
residual NO in case D, ran `phase4b_four.classify` on the same pair with the same seed.
"""
import functools
import itertools
import json
import multiprocessing
import os
import random
import resource
import sys
import time
from ast import literal_eval
from collections import Counter

HERE = os.path.abspath(sys.argv[1])
sys.path.insert(0, HERE)
import phase4b_four as B  # noqa: E402

O, RC, P = B.O, B.RC, B.P
_GS = []


def graphs():
    if not _GS:
        _GS.extend(B.graphs())
    return _GS


def used(D, pair):
    """For each chain of the joint of the line-5 pair, the number of latents (bidirected edges)
    it uses: H of section B8.1 has these edges only. 0 is a chain at one vertex."""
    return sorted(len(u) for _, _, u in B.N.chains(D, *pair))


@functools.lru_cache(maxsize=None)
def units_of(gi):
    """The units of graph class gi: the indices of its events whose labels are all 0."""
    pa, bi = graphs()[gi]
    return tuple(i for i, e in enumerate(B.events(P.ADMG(B.n, [list(p) for p in pa], bi))) if B.zero(e))


def graph_record(gi, units=None):
    """Every part-A query on graph class gi (on the given units only, if any): the counts, and
    the D-open queries."""
    resource.setrlimit(resource.RLIMIT_AS, (1100 << 20, 1100 << 20))
    t0 = time.time()
    pa, bi = graphs()[gi]
    D = O.Decider(P.ADMG(B.n, [list(p) for p in pa], bi))
    ev = B.events(D.G)
    st, opened = Counter(), []
    for i, e in enumerate(ev):
        if not B.zero(e) or (units is not None and i not in units):
            continue
        rest = [x for x in ev if x != e]
        qs = itertools.chain((([e], list(d)) for k in (1, 2) for d in itertools.combinations(rest, k)),
                             (([e, f], [x]) for f in ev[i + 1:] for x in rest if x != f))
        for g, d in qs:
            if not B.least(g, d):
                continue
            st['queries'] += 1
            try:
                _, how, pair, _ = D.decide(g, d)
                if how != 'residual':
                    continue
                st['residual'] += 1
                case = RC.case_of(D, *pair)[0]
                st['case ' + case] += 1
                if case != 'D':
                    continue
                if RC.noisy_chain_witness(D, *pair):
                    st['D-chain'] += 1
                    continue
                st['D-open'] += 1
                w = O.find_witness(D, *pair, pair, random.Random(repr((D.G.pa, D.G.bi, *pair))))
                st['D-open, witness ' + (w[0] if w else 'none')] += 1
                opened.append([repr(g), repr(d), repr(pair), w[0] if w else None, used(D, pair)])
            except MemoryError:
                D.memo.clear()
                st['out of memory'] += 1
                opened.append([repr(g), repr(d), None, 'memory'])
    return {'graph': gi, 'units': units, 'pa': [list(p) for p in pa], 'bi': [list(b) for b in bi],
            'events': len(ev), 'stats': st, 'open': opened, 'seconds': round(time.time() - t0, 1)}


def done_in(out):
    """The records of OUT, merged per graph. A record covers its graph's units listed in
    'units', or all of them when 'units' is None; a graph is complete when every unit is
    covered."""
    if not os.path.exists(out):
        return {}
    with open(out, encoding='utf-8') as fh:
        rows = [json.loads(line) for line in fh if line.strip()]
    recs = {}
    for r in rows:
        m = recs.setdefault(r['graph'], {**r, 'stats': Counter(), 'open': [], 'seconds': 0,
                                         'covered': set()})
        m['stats'].update(r['stats'])
        m['open'] += r['open']
        m['seconds'] += r['seconds']
        cov = set(units_of(r['graph'])) if r.get('units') is None else set(r['units'])
        assert not cov & m['covered'], f'graph {r["graph"]}: a unit is recorded twice'
        m['covered'] |= cov
    return recs


def complete(recs):
    return {gi: r for gi, r in recs.items() if r['covered'] == set(units_of(gi))}


def count(out, opt):
    t0, limit = time.time(), float(opt.get('--seconds', 420))
    if os.path.exists(out):  # a call cut off while writing leaves a partial last line
        with open(out, 'rb+') as fh:
            data = fh.read()
            if data and not data.endswith(b'\n'):
                fh.truncate(data.rfind(b'\n') + 1)
    recs = done_in(out)
    # the arc-free graphs first (the order changes no result)
    order = sorted(range(len(graphs())), key=lambda gi: (bool(graphs()[gi][1]), gi))
    todo = [(gi, [i]) for gi in order
            for i in units_of(gi) if i not in recs.get(gi, {'covered': set()})['covered']]
    jobs = int(opt.get('--jobs', 2))
    n_done = 0
    with multiprocessing.get_context('fork').Pool(jobs, maxtasksperchild=20) as pool, \
            open(out, 'a', encoding='utf-8') as fh:
        live, it = set(), iter(todo)
        while True:
            while len(live) < jobs and time.time() - t0 < limit:
                task = next(it, None)
                if task is None:
                    break
                live.add(pool.apply_async(graph_record, task))
            if not live:
                break
            ready = {r for r in live if r.ready()}
            for r in ready:
                fh.write(json.dumps(r.get()) + '\n')
                fh.flush()
                n_done += 1
            live -= ready
            if not ready:
                time.sleep(0.2)
    left = len(todo) - n_done
    print(f'{n_done} units this call, {left} left, {round(time.time() - t0)} s')
    return 0


def shape(g, d):
    """The shape of a query: per event, the vertex, the subscript's vertices and labels, the
    label, with vertices named in order of first appearance (gamma first)."""
    names = {}

    def nm(v):
        return names.setdefault(v, len(names))
    out = []
    for part in (g, d):
        out.append(tuple((nm(v), tuple((nm(u), y) for u, y in s), x) for v, s, x in part))
    return tuple(out)


def canon(g, d):
    """The shape up to the order of the events in gamma and in delta and of the entries of each
    subscript (unit H1): the least `shape`, with subscripts sorted, over the orders of the events."""
    best = None
    for gp in itertools.permutations(g):
        for dp in itertools.permutations(d):
            s = shape(list(gp), list(dp))
            s = tuple(tuple((v, tuple(sorted(sub)), x) for v, sub, x in part) for part in s)
            best = s if best is None or s < best else best
    return best


def fmt(e):
    v, s, x = e
    sub = ','.join(f'v{u}={y}' for u, y in s)
    return f'V{v}' + (f'_{{{sub}}}' if sub else '') + f'={x}'


def gstr(pa, bi):
    arrows = [f'V{u}→V{v}' for v in range(len(pa)) for u in pa[v]]
    arcs = [f'V{a}↔V{b}' for a, b in bi]
    return ', '.join(arrows + arcs) or 'no edge'


def report(out):
    allrecs = done_in(out)
    recs = complete(allrecs)
    total = len(graphs())
    st = sum((Counter(r['stats']) for r in recs.values()), Counter())
    print(f'graphs: {len(recs)} of {total}; CPU seconds: {round(sum(r["seconds"] for r in recs.values()))}')
    for k in sorted(st):
        print(f'{k}: {st[k]}')
    rows = [(r, q) for r in recs.values() for q in r['open']]
    for r, q in rows:
        if len(q) == 4 and q[2]:  # recorded before the chains were kept
            q.append(used(O.Decider(P.ADMG(B.n, r['pa'], r['bi'])), literal_eval(q[2])))
    free = [(r, q) for r, q in rows if not r['bi']]
    hfree = [(r, q) for r, q in rows if q[2] and not any(q[4])]
    print(f'D-open queries whose every chain runs without a latent (H without a bidirected edge, '
          f'B8.1): {len(hfree)}; with some chain through latents: {len(rows) - len(hfree)}')
    print('  by the latents of the chains:', dict(sorted(Counter(tuple(q[4]) for r, q in rows
                                                                if q[2]).items())))
    hshapes = Counter(shape(*literal_eval(q[2])) for r, q in hfree)
    print(f'  those without a latent, line-5 pairs by shape: {len(hshapes)} shapes')
    nv = Counter(len({e[0] for e in literal_eval(q[2])[1]}) for r, q in hfree)
    print(f'  by the number of vertices delta\' reads: {dict(sorted(nv.items()))}; shapes held by '
          f'one query: {sum(c == 1 for c in hshapes.values())}')
    cshapes = Counter(canon(*literal_eval(q[2])) for r, q in hfree)
    print(f'  up to the order of the events and of subscript entries: {len(cshapes)} shapes, '
          f'{sum(c == 1 for c in cshapes.values())} held by one query; the largest:')
    for s, c in sorted(cshapes.items(), key=lambda t: (-t[1], t[0]))[:12]:
        print(f'  {c:5d}  gamma {" ∧ ".join(map(fmt, s[0]))}  |  delta {" ∧ ".join(map(fmt, s[1]))}')
    print('  as written (the order of first appearance):')
    for s, c in sorted(hshapes.items(), key=lambda t: (-t[1], t[0])):  # all of them (H1)
        print(f'  {c:4d}  gamma {" ∧ ".join(map(fmt, s[0]))}  |  delta {" ∧ ".join(map(fmt, s[1]))}')
    print(f'\nD-open queries: {len(rows)}, on {sum(bool(r["open"]) for r in recs.values())} graphs')
    print(f'arc-free D-open queries (graph without a bidirected edge): {len(free)}, '
          f'on {len(set(r["graph"] for r, _ in free))} graphs')
    sizes = Counter((len(literal_eval(q[2])[0]), len(literal_eval(q[2])[1])) for r, q in rows if q[2])
    print('line-5 pair sizes (|gamma\'|, |delta\'|), all D-open:', dict(sorted(sizes.items())))
    same = sum(literal_eval(q[2]) == (literal_eval(q[0]), literal_eval(q[1])) for r, q in rows if q[2])
    print(f'D-open queries whose line-5 pair is the query itself: {same}')
    print('\narc-free D-open, by graph:')
    for gi, c in sorted(Counter(r['graph'] for r, _ in free).items()):
        print(f'  graph {gi} ({gstr(recs[gi]["pa"], recs[gi]["bi"])}): {c}')
    shapes = Counter(shape(*literal_eval(q[2])) for r, q in free if q[2])
    print(f'\narc-free D-open, line-5 pairs by shape (vertices renamed in order of appearance): '
          f'{len(shapes)} shapes')
    for s, c in sorted(shapes.items(), key=lambda t: (-t[1], t[0])):
        print(f'  {c:4d}  gamma {" ∧ ".join(map(fmt, s[0]))}  |  delta {" ∧ ".join(map(fmt, s[1]))}')
    gens = Counter(q[3] for r, q in free)
    print('arc-free D-open, witness of find_witness at budget 4:', dict(gens))
    none = [(r, q) for r, q in rows if q[3] is None]
    print(f'\nD-open queries for which find_witness finds no witness at budget 4: {len(none)} '
          f'({sum(not r["bi"] for r, _ in none)} arc-free)')
    print('  by the latents of the chains:', dict(sorted(Counter(tuple(q[4]) for r, q in none).items())))
    print('  by the number of vertices delta\' reads:',
          dict(sorted(Counter(len({e[0] for e in literal_eval(q[2])[1]}) for r, q in none).items())))
    dags = Counter(gstr(r['pa'], []) for r, q in none)
    print(f'  on {len(dags)} DAGs and {len(set(r["graph"] for r, _ in none))} graph classes; the DAGs '
          f'with the most:', dict(dags.most_common(8)))
    for r, q in sorted(none, key=lambda t: (t[0]['graph'], t[1])):
        print(f'  graph {r["graph"]} pa {r["pa"]} bi {r["bi"]} gamma {q[0]} delta {q[1]}')
    mem = [(r, q) for r, q in rows if q[3] == 'memory']
    print(f'queries out of memory: {len(mem)}')
    return 0 if len(recs) == total and not mem else 1


def settled_report(settled):
    """Step 2's results, one line per query, and the queries left unsettled (candidates)."""
    with open(settled, encoding='utf-8') as fh:
        rows = [json.loads(line) for line in fh if line.strip()]
    print(f'\nsettled: {len(rows)} D-open queries without a witness at budget 4')
    kinds, same = Counter(), Counter()
    cand = []
    for r in rows:
        pa, bi, g, d = r['row']
        verdict, how, pair = r['m']
        search, b11 = r.get('search'), r.get('b11', {})
        # every D-open query's own line-5 pair (idcStarA's) is the query itself (report)
        pm, q0 = literal_eval(pair), (literal_eval(g), literal_eval(d))
        same['the query itself' if pm == q0 else
             'gamma rewritten (step M), delta the same' if pm[1] == q0[1] else 'delta changed'] += 1
        yes = {k: v for k, v in b11.items() if v[0] or v[1]}
        kinds[(verdict, how, r.get('case'), search, bool(yes))] += 1
        if verdict == 'NO' and how == 'residual' and search is None and not yes:
            cand.append(r)
        print(f'  pa {pa} bi {bi} gamma {g} delta {d}: idcStarM {verdict} {how}'
              + (f', case {r["case"]}, separated by {search}' if how == 'residual' else '')
              + (f', B11 YES {yes}' if yes else ''))
    print('summary (idcStarM verdict, line, case, what separates, a B11 test says YES):')
    for k, c in kinds.most_common():
        print(f'  {c}: {k}')
    print('idcStarM\'s line-5 pair:', dict(same))
    print(f'candidates (NO residual, nothing separates, no B11 YES): {len(cand)}')
    for r in cand:
        print('  CANDIDATE', r['row'])
    return 1 if cand else 0


def settle_one(row):
    """Step 2 for one query: idcStarM's answer, and on a residual NO B10's search with decider m."""
    resource.setrlimit(resource.RLIMIT_AS, (1100 << 20, 1100 << 20))
    pa, bi, g, d = row
    g, d = literal_eval(g), literal_eval(d)
    B.DECIDER = 'm'
    D = O.Decider(P.ADMG(B.n, [list(p) for p in pa], bi))
    t0 = time.time()
    verdict, how, pair, _ = B.decide(D, g, d)
    res = {'row': row, 'm': [verdict, how, repr(pair)]}
    if how == 'residual':
        res['case'] = RC.case_of(D, *pair)[0]
        if res['case'] == 'D':
            res['search'] = B.classify(D, *pair, Counter(), [])
        else:
            res['search'] = 'case J: lemma J'
        tests = {}
        for test in (B.b11, B.b11_gamma):
            tests[test.__name__] = [test(D, g, d), test(D, *pair)]
        res['b11'] = tests
    res['seconds'] = round(time.time() - t0, 1)
    return res


def settle(out, settled, opt):
    t0, limit = time.time(), float(opt.get('--seconds', 420))
    rows = [[r['pa'], r['bi'], q[0], q[1]] for r in sorted(complete(done_in(out)).values(),
                                                           key=lambda r: r['graph'])
            for q in r['open'] if q[3] is None]
    have = set()
    if os.path.exists(settled):
        with open(settled, encoding='utf-8') as fh:
            have = {json.dumps(json.loads(line)['row']) for line in fh if line.strip()}
    todo = [r for r in rows if json.dumps(r) not in have]
    jobs = int(opt.get('--jobs', 1))
    with multiprocessing.get_context('fork').Pool(jobs) as pool, open(settled, 'a', encoding='utf-8') as fh:
        live, it, n_done = set(), iter(todo), 0
        while True:
            while len(live) < jobs and time.time() - t0 < limit:
                r = next(it, None)
                if r is None:
                    break
                live.add(pool.apply_async(settle_one, (r,)))
            if not live:
                break
            ready = {x for x in live if x.ready()}
            for x in ready:
                fh.write(json.dumps(x.get()) + '\n')
                fh.flush()
                n_done += 1
            live -= ready
            if not ready:
                time.sleep(0.2)
    print(f'{n_done} queries this call, {len(todo) - n_done} left')
    return 0


def main():
    args = sys.argv[2:]
    opt = {a: args[i + 1] for i, a in enumerate(args) if a.startswith('--')}
    if args[0] == 'count':
        return count(args[1], opt)
    if args[0] == 'report':
        rc = report(args[1])
        return settled_report(args[2]) or rc if len(args) > 2 and not args[2].startswith('--') else rc
    if args[0] == 'settle':
        return settle(args[1], args[2], opt)
    raise SystemExit('unknown command')


if __name__ == '__main__':
    sys.exit(main())
