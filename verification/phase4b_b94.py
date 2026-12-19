r"""Phase 4b, unit B9.4 (docs/design-b9.md, section "B9.4"): conjecture R_M.2.

Usage: python3 -I verification/phase4b_b94.py verification [--graphs-a A] [--graphs-a4 B]
                                                           [--graphs-x X]
       (about 9 minutes at the defaults). Recorded output: phase4b_b94_output.txt.

R_M.2 (docs/design-phase4b.md, B14.9) says no NO of `idcStarM` has an L2 line-5 pair whose
joint is zeroQ, since such a query is identifiable. Line 3 runs before the merge step M, so
a joint that only M makes zeroQ would be a NO on an identifiable query. It was checked on
D12 only; B10's search reads L1 and L2 NOs as exact and would not have noticed it.

The gap is in line 5, not in the order of the lines. Line 3's rule is "joint zeroQ -> YES"
with no condition on delta (delta's own zeroQ is line 1). Line 5 instead asks for BOTH
ctfCheck(gamma and delta) and ctfCheck(delta), so a pair whose joint is zeroQ while delta
fails ctfCheck is answered NO, although its conditional is 0 wherever delta is possible.

Three searches, in order of what they settle:

  exists  Does that configuration exist at all, as a raw pair? Over the first X graph
          classes of B10's corpus (phase4b_four.graphs()), every pair with gamma one event
          and delta one to three, classified by ctfCheck of the joint and of delta.
  d12     Does `idcStarM` ever reach one at line 5? Every query of D12's corpus.
  four    The same on B10's four-vertex corpus, on the graph classes that contain a directed
          chain of three vertices, where B11's and B15's mechanisms live: part-A shapes
          (gamma one event, delta one or two; first A classes) and part-A4 shapes (gamma one
          event, delta three; first B classes), counting the rounds in which M rewrote or
          dropped an event (phase4b_b14.M_CHANGED).

The bounds are graph-class counts, not time, so a run is reproducible.
"""
import itertools
import os
import sys
import time
from collections import Counter

sys.path.insert(0, os.path.abspath(sys.argv[1]))
import phase4b_b14 as B  # noqa: E402
import phase4b_four as F  # noqa: E402
import phase4b_oracle as O  # noqa: E402

N = 4


def arg(name, default):
    return int(sys.argv[sys.argv.index(name) + 1]) if name in sys.argv else default


def has_chain(pa):
    """A directed chain a -> b -> c on three distinct vertices."""
    return any(a in pa[b] and b in pa[c]
               for a in range(N) for b in range(N) for c in range(N)
               if len({a, b, c}) == 3)


def decider(pa, bi):
    return O.Decider(F.P.ADMG(N, [list(p) for p in pa], bi))


def shapes(ev, i, sizes):
    """Queries with gamma the i-th event and delta of the given sizes, canonical only."""
    e = ev[i]
    rest = [x for x in ev if x != e]
    for k in sizes:
        for d in itertools.combinations(rest, k):
            g, d = [e], list(d)
            if F.least(g, d):
                yield g, d


def search_exists(graphs, st, ex):
    """Does a pair with joint zeroQ and delta failing ctfCheck exist?"""
    nq = 0
    for pa, bi in graphs:
        D = decider(pa, bi)
        ev = F.events(D.G)
        for i in range(len(ev)):
            for g, d in shapes(ev, i, (1, 2, 3)):
                nq += 1
                cj, cd = D.check(g + d), D.check(d)
                st[f'joint {cj} / delta {cd}'] += 1
                if cj == 'zero' and cd == 'fail':
                    st['the configuration'] += 1
                    if len(ex) < 3:
                        ex.append((pa, bi, g, d))
    return nq


def search_reached(rows, st, hits, track=False):
    """Does `idcStarM` ever answer NO on a line-5 pair whose joint is zeroQ?"""
    nq = 0
    for D, g, d in rows:
        nq += 1
        if track:
            B.M_CHANGED[0] = B.M_CHANGED[1] = False
        try:
            verdict, how, pair, _ = B.run(D, g, d, True)
        except Exception as e:                                   # noqa: BLE001
            st[f'error {type(e).__name__}'] += 1
            continue
        if track and (B.M_CHANGED[0] or B.M_CHANGED[1]):
            st['M rewrote or dropped an event'] += 1
        if verdict == 'NO' and pair is not None:
            g2, d2 = pair
            st[f'NO {how}'] += 1
            if D.check(g2 + d2) == 'zero':
                st[f'REACHED: NO {how}, joint zeroQ'] += 1
                hits.append((g, d, g2, d2, how, D.check(d2)))
        else:
            st[verdict] += 1
    return nq


def rows_d12():
    for r in O.d9_rows():
        yield O.Decider(r['G']), r['g'], r['d']
    for G, g, d in O.small_corpus():
        yield O.Decider(G), g, d


def rows_four(graphs, sizes):
    for pa, bi in graphs:
        D = decider(pa, bi)
        ev = F.events(D.G)
        for i in range(len(ev)):
            for g, d in shapes(ev, i, sizes):
                yield D, g, d


def report(name, nq, secs, st, hits=None, ex=None):
    print(f'\n== {name}: {nq} searched in {secs:.0f}s')
    for k in sorted(st):
        print(f'   {k}: {st[k]}')
    if ex:
        print('   smallest examples (pa, bi, gamma, delta):')
        for e in ex:
            print(f'     {e}')
    if hits is not None:
        print(f'   REACHED: {len(hits)}')
        for h in hits[:3]:
            print(f'     {h}')


def main():
    ga, g4, gx = arg('--graphs-a', 60), arg('--graphs-a4', 40), arg('--graphs-x', 150)
    graphs = F.graphs()
    chain = [g for g in graphs if has_chain(g[0])]
    print(f'{len(graphs)} graph classes on {N} vertices, {len(chain)} with a directed chain')
    print(f'bounds: exists {gx}, part A {ga}, part A4 {g4} classes')

    t = time.time()
    st, ex = Counter(), []
    nq = search_exists(graphs[:gx], st, ex)
    report('exists (does the configuration exist)', nq, time.time() - t, st, ex=ex)

    t = time.time()
    st, hits = Counter(), []
    nq = search_reached(rows_d12(), st, hits)
    report("d12 (does idcStarM reach one)", nq, time.time() - t, st, hits)

    t = time.time()
    st, h2 = Counter(), []
    nq = search_reached(rows_four(chain[:ga], (1, 2)), st, h2, track=True)
    report('four, part A shapes', nq, time.time() - t, st, h2)

    t = time.time()
    st, h3 = Counter(), []
    nq = search_reached(rows_four(chain[:g4], (3,)), st, h3, track=True)
    report('four, part A4 shapes', nq, time.time() - t, st, h3)

    total = len(hits) + len(h2) + len(h3)
    print(f'\nR_M.2 counterexamples reached: {total}')
    sys.exit(1 if total else 0)


if __name__ == '__main__':
    main()
