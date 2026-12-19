r"""Phase 4b, unit B9.1 (docs/design-b9.md, section "11"): can the channel be built in `G`?

Usage: python3 -I verification/phase4b_b91.py verification   (about 30 seconds).
       Recorded output: phase4b_b91_output.txt.

`Idc.exists_bpath` needs `Disjoint Y X`, `Disjoint Y W` and `Disjoint X W`, and `Idc.lemmaP`
needs `Disjoint W X` as well. The question of section 7's unit B9.1 is whether the rescue
setting can meet them. Read in `G`, with the obvious reading

  X = the vertices the pair intervenes on (the union of the subscript domains)
  Y = the vertices of gamma'
  W = the vertices of delta'

it measures how many case-D residual pairs of D12's corpus satisfy each. The answer is in
section 11 of the design note: it is not a near miss, and the dominant failure is intrinsic
to counterfactual queries, which is why the channel has to be built in the twin graph
instead.

Exit 0 always: this is a measurement, not a check.
"""
import os
import sys
import time
from collections import Counter

sys.path.insert(0, os.path.abspath(sys.argv[1]))
import phase4b_oracle as O  # noqa: E402
import phase4b_r_cases as R  # noqa: E402


def verts(q):
    return set(v for v, _s, _x in q)


def subs(q):
    return set(u for _v, s, _x in q for u, _y in s)


def main():
    t0 = time.time()
    rows = [(O.Decider(r['G']), r['g'], r['d']) for r in O.d9_rows()]
    rows += [(O.Decider(G), g, d) for (G, g, d) in O.small_corpus()]
    print(f"{len(rows)} queries of D12's corpus ({time.time() - t0:.0f}s)", flush=True)

    st, ex = Counter(), {}
    for D, g, d in rows:
        _v, how, pair, _ = D.decide(g, d)
        if how != 'residual':
            continue
        g1, d1 = pair
        case, _c, _f = R.case_of(D, g1, d1)
        if case != 'D':
            continue
        X, Y, W = subs(g1) | subs(d1), verts(g1), verts(d1)
        tests = {'Disjoint Y X': not (Y & X),
                 'Disjoint Y W': not (Y & W),
                 'Disjoint X W': not (X & W)}
        st['case-D residual pairs'] += 1
        for k, ok in tests.items():
            st[f'{k}: {ok}'] += 1
            if not ok and k not in ex:
                ex[k] = (g1, d1, sorted(X), sorted(Y), sorted(W))
        if all(tests.values()):
            st['all three hold'] += 1

    print()
    for k in sorted(st):
        print(f'  {k}: {st[k]}')
    print('\n  first failure of each (gamma\', delta\', X, Y, W):')
    for k in sorted(ex):
        print(f'    {k}: {ex[k]}')
    print(f'\n{time.time() - t0:.0f}s')


if __name__ == '__main__':
    main()
