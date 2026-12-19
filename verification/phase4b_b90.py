r"""B9.0: the size of delta' on residual queries of D12's corpus, split by case J / case D.

Usage: python3 -I /tmp/b90.py verification
"""
import os, sys, time
from collections import Counter

sys.path.insert(0, os.path.abspath(sys.argv[1]))
import phase4b_oracle as O
import phase4b_r_cases as R

t0 = time.time()
rows = [('d9', r['G'], r['g'], r['d']) for r in O.d9_rows()]
rows += [('small', G, g, d) for (G, g, d) in O.small_corpus()]
print(f'corpus rows: {len(rows)}  ({time.time()-t0:.0f}s)', flush=True)

deciders = {}
st = Counter()
dsize = {'J': Counter(), 'D': Counter()}
gsize = {'J': Counter(), 'D': Counter()}
cross = Counter()
n = 0
for name, G, g, d in rows:
    D = deciders.setdefault((tuple(G.pa), tuple(G.bi)), O.Decider(G))
    verdict, how, pair, _ = D.decide(g, d)
    if how != 'residual':
        continue
    g1, d1 = pair
    case, chains, facts = R.case_of(D, g1, d1)
    st[f'residual, case {case}'] += 1
    dsize[case][len(d1)] += 1
    gsize[case][len(g1)] += 1
    if case == 'D':
        cross[(len(g1), len(d1))] += 1
    n += 1
    if n % 500 == 0:
        print(f'  {n} residual so far ({time.time()-t0:.0f}s)', flush=True)

print()
for k in sorted(st):
    print(f'{k}: {st[k]}')
print()
for case in ('J', 'D'):
    tot = sum(dsize[case].values())
    if not tot:
        continue
    print(f"case {case}: |delta'| histogram over {tot} residual queries")
    for k in sorted(dsize[case]):
        v = dsize[case][k]
        print(f"  |delta'| = {k}: {v}  ({100*v/tot:.1f}%)")
    print(f"  |gamma'|: " + ', '.join(f'{k}->{gsize[case][k]}' for k in sorted(gsize[case])))
    print()
print("case D cross-tab (|gamma'|, |delta'|):")
for k in sorted(cross):
    print(f'  {k}: {cross[k]}')
print(f'\ntotal {time.time()-t0:.0f}s')
