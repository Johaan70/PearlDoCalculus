r"""Phase 4b, unit B9.5 (docs/design-b9.md, section "10"): ctfCheck on short conjunctions.

Usage: python3 -I verification/phase4b_b95.py verification [--graphs-c C]
       (about 3 minutes). Recorded output: phase4b_b95_output.txt.

B9.0 found that no residual line-5 pair of D12's corpus has a delta' of one event. The
reason is not special to residual pairs, nor to the algorithm's reachable states:

  Lemma.      ctfCheck q = true whenever q has at most one event.
  Corollary.  Every L2 and every residual line-5 pair has |delta'| >= 2, since both
              classes ask for ctfCheck(delta') to fail.

Two parts:

  lemma      Exhaustive, not a sample: every graph class on four vertices
             (phase4b_four.graphs()), ctfCheck of the empty conjunction and of every
             single event, with pairs as a control to show that `fail` is reachable at
             length 2. Exit 1 on a failure at length <= 1.
  corollary  The line-5 pair's size by class of NO, for idcStarA (the oracle's decide) and
             idcStarM (phase4b_b14.run), on D12's corpus and on the first C chain graph
             classes of B10's corpus. L1 NOs have |delta'| of 0 and 1 in abundance; L2 and
             residual never do.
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
    return any(a in pa[b] and b in pa[c]
               for a in range(N) for b in range(N) for c in range(N)
               if len({a, b, c}) == 3)


def decider(pa, bi):
    return O.Decider(F.P.ADMG(N, [list(p) for p in pa], bi))


def part_lemma(graphs):
    """ctfCheck on every conjunction of at most one event, over every graph class."""
    st, bad = Counter(), []
    for pa, bi in graphs:
        D = decider(pa, bi)
        st[f'length 0: {D.check([])}'] += 1
        if D.check([]) == 'fail':
            bad.append((pa, bi, None))
        ev = F.events(D.G)
        for e in ev:
            r = D.check([e])
            st[f'length 1: {r}'] += 1
            if r == 'fail':
                bad.append((pa, bi, e))
        for i in range(0, len(ev), 7):                     # control, a sample of pairs
            for j in range(i + 1, min(i + 8, len(ev))):
                st[f'length 2 (control): {D.check([ev[i], ev[j]])}'] += 1
    return st, bad


def part_corollary(rows):
    """The size of the line-5 pair's delta', by class of NO, for both algorithms."""
    st = {'A': Counter(), 'M': Counter()}
    for D, g, d in rows:
        for tag, (v, how, pair, _) in (('A', D.decide(g, d)), ('M', B.run(D, g, d, True))):
            if v == 'NO' and pair is not None:
                st[tag][f"{how}, |delta'| = {len(pair[1])}"] += 1
    return st


def rows_d12():
    for r in O.d9_rows():
        yield O.Decider(r['G']), r['g'], r['d']
    for G, g, d in O.small_corpus():
        yield O.Decider(G), g, d


def rows_four(graphs):
    for pa, bi in graphs:
        D = decider(pa, bi)
        ev = F.events(D.G)
        for i, e in enumerate(ev):
            rest = [x for x in ev if x != e]
            for k in (1, 2, 3):
                for dd in itertools.combinations(rest, k):
                    g, d = [e], list(dd)
                    if F.least(g, d):
                        yield D, g, d


def main():
    gc = arg('--graphs-c', 15)
    graphs = F.graphs()
    chain = [g for g in graphs if has_chain(g[0])]
    print(f'{len(graphs)} graph classes on {N} vertices, {len(chain)} with a directed chain')

    t = time.time()
    st, bad = part_lemma(graphs)
    print(f'\n== lemma: all {len(graphs)} classes, exhaustive, in {time.time() - t:.0f}s')
    for k in sorted(st):
        print(f'   {k}: {st[k]}')
    print(f'   failures at length <= 1: {len(bad)}')
    for b in bad[:5]:
        print(f'     {b}')

    t = time.time()
    st12 = part_corollary(rows_d12())
    print(f"\n== corollary, D12's corpus, in {time.time() - t:.0f}s")
    for tag in ('A', 'M'):
        print(f'   idcStar{tag}:')
        for k in sorted(st12[tag]):
            print(f'     {k}: {st12[tag][k]}')

    t = time.time()
    st4 = part_corollary(rows_four(chain[:gc]))
    print(f'\n== corollary, first {gc} chain classes, in {time.time() - t:.0f}s')
    for tag in ('A', 'M'):
        print(f'   idcStar{tag}:')
        for k in sorted(st4[tag]):
            print(f'     {k}: {st4[tag][k]}')

    short = sum(v for d in (st12, st4) for tag in d for k, v in d[tag].items()
                if ('L2' in k or 'residual' in k) and ("= 0" in k or "= 1" in k))
    print(f'\nfailures at length <= 1: {len(bad)};'
          f" L2 or residual pairs with |delta'| <= 1: {short}")
    sys.exit(1 if bad or short else 0)


if __name__ == '__main__':
    main()
