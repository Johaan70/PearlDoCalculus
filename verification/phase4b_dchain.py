r"""Phase 4b, unit B7 (docs/design-phase4b.md, section "B7"): the noisy chain models on D12's
case-D residual queries, as exact polynomials in the noise.

Usage: python3 -I verification/phase4b_dchain.py verification [--part K M] [--limit L]
  --part K M: only the case-D queries whose index (in corpus order) is K modulo M.
  --limit L: only the first L of them (a test).
  The recorded output is phase4b_dchain_output.txt.

For each residual query in case D (phase4b_r_cases.py) and each chain of the joint (W3's
construction, as there), the models A (c = true) and B (c = false) get noise eps at every
observed vertex (lemma N's noise: a uniformly random response function). Every probability
is then a polynomial in eps of degree at most n, the number of observed vertices. It is
computed exactly, by interpolation at n + 1 points, for
  N_A = P_A(gamma' and delta'), D_A = P_A(delta'), N_B, D_B (the same in B),
and the script checks, exactly:
  (a) D_A(0) = N_A(0) > 0: without noise, A's conditional is 1 (case D);
  (b) N_B(0) = D_B(0) = 0, and ord N_B >= ord D_B = k >= 1;
  (c) the cross difference Delta = N_A D_B - N_B D_A has order k, with leading coefficient
      N_A(0) (d_k - n_k), where d_k, n_k are the eps^k coefficients of D_B, N_B
      (lemma B7.2); d_k - n_k >= 0 always.
The chains of a query are taken in the port's order, up to the first with Delta != 0; the
query's class is that chain's: 'first order' (d_k > n_k) or 'higher order' (d_k = n_k, with
the order of Delta), or 'Delta = 0' if every chain has Delta = 0. The chain counts cover
the chains examined.
Each examined chain is also sorted by lemma B7.4: Delta = N_A R_B - N_B R_A with
R = D - N = P(delta' and not gamma'), all four non-negative polynomials, so the leading
terms can cancel only when ord R_B = ord N_B + ord R_A.
A chain separates for all small eps > 0 iff Delta is not the zero polynomial (lemma B7.1);
d_k > n_k is the first-order case of that (lemma B7.3). The classes are compared with D12's
D-chain / D-open split (phase4b_r_cases.noisy_chain_witness, at eps = 1/1000).
"""
import os
import sys
import time
from collections import Counter
from fractions import Fraction as F

sys.path.insert(0, os.path.abspath(sys.argv[1]))
import phase4b_oracle as O  # noqa: E402
import phase4b_r_cases as RC  # noqa: E402


def interp(xs, ys):
    """The coefficients (lowest first) of the polynomial through the points, exactly."""
    n = len(xs)
    coef = [F(0)] * n
    for i in range(n):
        basis, den = [F(1)], F(1)
        for j in range(n):
            if j != i:
                basis = [F(0)] + basis
                for t in range(len(basis) - 1):
                    basis[t] -= xs[j] * basis[t + 1]
                den *= xs[i] - xs[j]
        for t in range(n):
            coef[t] += ys[i] * basis[t] / den
    return coef


def order(c):
    return next((i for i, x in enumerate(c) if x != 0), None)


def mul(a, b):
    r = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def chain_polys(D, g, d):
    """For each chain of the joint, lazily: (N_A, D_A, N_B, D_B) as coefficient lists. B is
    the model in which the joint has probability 0 without noise (Lean's c = false)."""
    n = D.G.n
    xs = [F(1, 10 * (i + 2)) for i in range(n + 1)]
    # one generator per eps, advanced together: the response functions of w3_models read
    # the generator's current chain, so each chain is computed before the next is built
    gens = [O.w3_models(D, g, d, g + d, x, (F(0), F(1))) for x in xs]
    for items in zip(*gens):
        rows = [[ms[p].prob(q) for p in (F(0), F(1)) for q in (g + d, d)] for _, ms in items]
        n0, d0, n1, d1 = [interp(xs, [r[t] for r in rows]) for t in range(4)]
        # orient: B is the one whose joint vanishes at eps = 0
        yield (n0, d0, n1, d1) if n1[0] == 0 else (n1, d1, n0, d0)


def orders_kind(NA, DA, NB, DB):
    """Delta = N_A R_B - N_B R_A, with R = D - N = P(delta' and not gamma') (lemma B7.4):
    compare ord R_B with ord N_B + ord R_A (the order of a zero polynomial is infinite)."""
    RA = [x - y for x, y in zip(DA, NA)]
    RB = [x - y for x, y in zip(DB, NB)]
    inf = float('inf')
    oA, oB, oN = (order(RA) if order(RA) is not None else inf,
                  order(RB) if order(RB) is not None else inf,
                  order(NB) if order(NB) is not None else inf)
    if oA == inf and oB == inf:
        return 'R_A = R_B = 0 (both conditionals 1 at every eps)'
    if oB < oN + oA:
        return 'ord R_B < ord N_B + ord R_A (Delta > 0 near 0)'
    if oB > oN + oA:
        return 'ord R_B > ord N_B + ord R_A (Delta < 0 near 0)'
    lead = NA[0] * RB[oB] - NB[oN] * RA[oA]
    return 'orders equal, leading terms ' + ('differ' if lead else 'cancel')


def main():
    rows = [('d9', r['G'], r['g'], r['d']) for r in O.d9_rows()]
    rows += [('small', G, g, d) for (G, g, d) in O.small_corpus()]
    st, deciders, ex = Counter(), {}, {}
    pk, pm = (int(sys.argv[sys.argv.index('--part') + 1]),
              int(sys.argv[sys.argv.index('--part') + 2])) if '--part' in sys.argv else (0, 1)
    lim = int(sys.argv[sys.argv.index('--limit') + 1]) if '--limit' in sys.argv else 10 ** 9
    seen = -1
    for name, G, g, d in rows:
        D = deciders.setdefault((tuple(G.pa), tuple(G.bi)), O.Decider(G))
        _, how, pair, _ = D.decide(g, d)
        if how != 'residual':
            continue
        g1, d1 = pair
        if RC.case_of(D, g1, d1)[0] != 'D':
            continue
        seen += 1
        if seen % pm != pk or seen // pm >= lim:
            continue
        t0 = time.time()
        d12 = 'D-chain' if RC.noisy_chain_witness(D, g1, d1) else 'D-open'
        cls = 'Delta = 0'
        for NA, DA, NB, DB in chain_polys(D, g1, d1):
            st['chains'] += 1
            st['(a) fails'] += not (DA[0] == NA[0] > 0)
            k, kn = order(DB), order(NB)
            st['(b) fails'] += not (NB[0] == DB[0] == 0 and k is not None and k >= 1 and
                                    (kn is None or kn >= k))
            delta = [x - y for x, y in zip(mul(NA, DB) + [F(0)], mul(NB, DA) + [F(0)])]
            dk, nk = DB[k], (NB[k] if kn is not None else F(0))
            st['(c) fails'] += not (order(delta) == k if dk != nk else
                                    (order(delta) is None or order(delta) > k)) or \
                dk - nk < 0 or delta[k] != NA[0] * (dk - nk)
            st[f'chains with k = {k}'] += 1
            kind = orders_kind(NA, DA, NB, DB)
            st['chain: ' + kind] += 1
            st['chains with Delta = 0'] += order(delta) is None
            st['chains with Delta != 0 but d_k = n_k'] += order(delta) is not None and dk == nk
            if dk > nk:
                cls = 'first order'
                st[f'{d12}, deciding chain: {kind}'] += 1
                break
            if order(delta) is not None:
                cls = 'higher order'
                st[f'higher order: order of Delta = {order(delta)}'] += 1
                st[f'{d12}, deciding chain: {kind}'] += 1
                break
        st[(name, d12, cls)] += 1
        print(f'  query {seen}: {name}, {G.n} observed, {len(G.bi)} latents, '
              f'{round(time.time() - t0, 1)} s', file=sys.stderr, flush=True)
        if (d12 == 'D-chain') != (cls != 'Delta = 0'):
            ex.setdefault((d12, cls), (G.pa, G.bi, g1, d1))
        if (name, cls) not in ex:
            ex[(name, cls)] = (G.pa, G.bi, g1, d1)
    for k in sorted(st, key=str):
        print(f'{k}: {st[k]}')
    for k in sorted(ex):
        print('example', k, ex[k])


if __name__ == '__main__':
    main()
