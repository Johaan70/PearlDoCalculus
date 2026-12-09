r"""Phase 4b, unit W4-B, step 4 (docs/design-phase4b.md, section "W4-A" and Progress v4.413):
the Lean construction of lemma W4 (PearlDoCalculus/Ctf/W4.lean) against D12's generator
w4_models (verification/phase4b_oracle.py), on D12's 18 W4 cases.

Usage: python3 -I verification/phase4b_w4_lean.py verification            (about a minute)
       python3 -I verification/phase4b_w4_lean.py verification --replay   (+ about 8 minutes)
  The recorded output is phase4b_w4_lean_output.txt.

CASES are the 18 residual queries of the small corpus that D12 witnesses with W4 (and with
no earlier generator), with W4's edge, vertex and argument. They were read off a replay of
D12's witness search (the same seed; every witness count equal to D12's recorded output);
--replay repeats that replay and checks the list.

For each case, w4_models draws a pair of models, and the script reads the base tables it drew
from the default arguments of its response functions. From those tables alone it builds the
two Lean models, `W4.Data.model false` and `true`, as Ctf/W4.lean defines them:
  * the base equations `base.f z` read the tables with the bit of l masked (they do not read
    l), and `alt` reads `tabx`; `A` is "the observed parents of v are x"; the bit of l is
    its value; sigma is the cycle of w's values other than x_w, and fixes x_w;
  * `f = Function.update (Function.update base.f w fw) v (fv s)`, with
    `fw n p = if bit then sigma (base.f w n p) else base.f w n p` and
    `fv s n p = if A p && (bit != s) then alt n p else base.f v n p`;
  * noise epsilon on every observed vertex (`noisy`), the latents unchanged.
It checks, exactly:
  1. the Lean models equal w4_models' models: the same value sets, latent laws, noise, and
     at every vertex the same response functions, pointwise, with the same weights;
  2. the hypotheses `W4.Hyp` hold on the instance (l latent with children exactly v and w,
     uniform; sigma sends only x_w to x_w; A forces w = x_w; base.f at v and w, alt and A
     blind to l), and (H4), |dom w| >= 3;
  3. verify_pair on the Lean models: the same P*, a positive observed law, delta possible,
     different conditionals; draws are repeated, as in D12, until one is a witness.
Finally the models of Examples/W4Smallest.lean (no noise) are rebuilt the same way, and their
P*, P(delta) and conditionals are computed: the same P*, P(delta) = 1/4 in both, and the
conditionals 1 and 0, as the Lean file proves.
"""
import itertools
import os
import random
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.abspath(sys.argv[1]))
import phase4b_oracle as O  # noqa: E402

P = O.P

# (pa, bi, gamma, delta, W4's edge, vertex v, argument x)
CASES = [
    ([(), (0,), ()], [(0, 1), (0, 2)], [(2, (), 0)], [(0, (), 0), (1, ((0, 1),), 0)], (0, 1), 1, (1,)),
    ([(), (0,), ()], [(0, 1), (1, 2)], [(2, (), 0)], [(0, (), 0), (1, ((0, 1),), 0)], (0, 1), 1, (1,)),
    ([(), (0,), ()], [(0, 1), (0, 2), (1, 2)], [(2, (), 0)], [(0, (), 0), (1, ((0, 1),), 0)], (0, 1), 1, (1,)),
    ([(), (0,), (1,)], [(0, 1), (0, 2)], [(2, ((0, 0),), 0)], [(0, (), 1), (1, ((0, 0),), 0)], (0, 1), 1, (0,)),
    ([(), (0,), (1,)], [(0, 1), (0, 2)], [(2, ((1, 0),), 0)], [(0, (), 0), (1, ((0, 1),), 0)], (0, 1), 1, (1,)),
    ([(), (0,), (1,)], [(0, 1), (1, 2)], [(0, (), 0)], [(1, ((0, 0),), 0), (2, ((1, 1),), 0)], (1, 2), 2, (1,)),
    ([(), (0,), (1,)], [(0, 1), (1, 2)], [(2, ((0, 0),), 0)], [(0, (), 1), (1, ((0, 0),), 0)], (0, 1), 1, (0,)),
    ([(), (0,), (1,)], [(0, 1), (1, 2)], [(2, ((1, 0),), 0)], [(0, (), 0), (1, ((0, 1),), 0)], (0, 1), 1, (1,)),
    ([(), (0,), (1,)], [(0, 2), (1, 2)], [(0, (), 0)], [(1, ((0, 0),), 0), (2, ((1, 1),), 0)], (1, 2), 2, (1,)),
    ([(), (0,), (1,)], [(0, 1), (0, 2), (1, 2)], [(0, (), 0)], [(1, ((0, 0),), 0), (2, ((1, 1),), 0)], (1, 2), 2, (1,)),
    ([(), (0,), (1,)], [(0, 1), (0, 2), (1, 2)], [(2, ((0, 0),), 0)], [(0, (), 1), (1, ((0, 0),), 0)], (0, 1), 1, (0,)),
    ([(), (0,), (1,)], [(0, 1), (0, 2), (1, 2)], [(2, ((1, 0),), 0)], [(0, (), 0), (1, ((0, 1),), 0)], (0, 1), 1, (1,)),
    ([(), (), (0, 1)], [(0, 1), (0, 2)], [(1, (), 0)], [(0, (), 0), (2, ((0, 1), (1, 0)), 0)], (0, 2), 2, (1, 0)),
    ([(), (), (0, 1)], [(0, 2), (1, 2)], [(0, (), 0)], [(1, (), 0), (2, ((0, 0), (1, 1)), 0)], (1, 2), 2, (0, 1)),
    ([(), (), (0, 1)], [(0, 1), (0, 2), (1, 2)], [(0, (), 0)], [(1, (), 0), (2, ((0, 0), (1, 1)), 0)], (1, 2), 2, (0, 1)),
    ([(), (0,), (0, 1)], [(0, 1), (1, 2)], [(0, (), 0)], [(1, ((0, 0),), 0), (2, ((0, 0), (1, 1)), 0)], (1, 2), 2, (0, 1)),
    ([(), (0,), (0, 1)], [(0, 2), (1, 2)], [(0, (), 0)], [(1, ((0, 0),), 0), (2, ((0, 0), (1, 1)), 0)], (1, 2), 2, (0, 1)),
    ([(), (0,), (0, 1)], [(0, 1), (0, 2), (1, 2)], [(0, (), 0)], [(1, ((0, 0),), 0), (2, ((0, 0), (1, 1)), 0)], (1, 2), 2, (0, 1)),
]


def lean_models(G, i, v, x, dom, lat, base, alt, eps, sigma=None):
    """`W4.Data.model false` and `true` of Ctf/W4.lean. base[z]: the list of (weight, base
    equation f(a, u)) of z's noise values; alt[c]: v's alternative equation at its c-th
    noise value. a: the observed parents' values; u: the values of z's latents (G.inc(z)).
    sigma: by default w4_models' cycle of w's values other than x_w."""
    w = [z for z in G.bi[i] if z != v][0]
    xw = x[G.pa[v].index(w)]
    if sigma is None:
        others = [y for y in dom[w] if y != xw]
        sigma = dict(zip(others, others[1:] + others[:1]))
        sigma[xw] = xw

    def bit(z, u):
        return u[G.inc(z).index(i)] == 1

    models = []
    for s in (False, True):
        laws = []
        for z in range(G.n):
            outs = []
            for c, (p, bf) in enumerate(base[z]):
                def fw(a, u, bf=bf):
                    return sigma[bf(a, u)] if bit(w, u) else bf(a, u)

                def fv(a, u, bf=bf, c=c, s=s):
                    return alt[c](a, u) if a == x and bit(v, u) != s else bf(a, u)
                outs.append((p, fv if z == v else fw if z == w else bf))
            laws.append(O.Law('table', dom[z], outs).noisy(eps))
        models.append(O.Model(G, dom, lat, laws, lambda z, y: y))
    return models, w, xw, sigma


def read_base(G, i, v, m):
    """The base tables w4_models drew, from its response functions' default arguments;
    the base equations read them with the bit of l masked."""
    base, alt = [], []
    for z in range(G.n):
        k = G.inc(z).index(i) if i in G.inc(z) else None
        row = []
        for p, fn in m.laws[z].out:
            _, tab, tabx, _, _ = fn.__defaults__

            def mask(u, k=k):
                return tuple(0 if j == k else y for j, y in enumerate(u))
            row.append((p, lambda a, u, tab=tab, mask=mask: tab[(a, mask(u))]))
            if z == v:
                alt.append(lambda a, u, tabx=tabx, mask=mask: tabx[(mask(u),)])
        base.append(row)
    return base, alt


def args_of(G, dom, z):
    return list(itertools.product(*[dom[q] for q in G.pa[z]]))


def lats_of(G, z):
    return list(itertools.product(*[range(2) for _ in G.inc(z)]))


def same_models(G, A, B):
    if A.dom != B.dom or A.lat != B.lat:
        return False
    for z in range(G.n):
        la, lb = A.laws[z], B.laws[z]
        if la.eps != lb.eps or len(la.out) != len(lb.out):
            return False
        for (pa_, fa), (pb, fb) in zip(la.out, lb.out):
            if pa_ != pb or any(fa(a, u) != fb(a, u) for a in args_of(G, A.dom, z)
                                for u in lats_of(G, z)):
                return False
    return True


def hyp_holds(G, i, v, w, xw, sigma, dom, lat, base, alt, x):
    def flip(z, u):
        k = G.inc(z).index(i)
        return tuple(1 - y if j == k else y for j, y in enumerate(u))
    blind = all(f(a, u) == f(a, flip(z, u))
                for z, fs in ((v, [bf for _, bf in base[v]] + alt), (w, [bf for _, bf in base[w]]))
                for f in fs for a in args_of(G, dom, z) for u in lats_of(G, z))
    return {
        'children of l are v, w': sorted(z for z in range(G.n) if i in G.inc(z)) == sorted((v, w)),
        'edge w -> v': w in G.pa[v],
        'l uniform': lat[i] == [(F(1, 2), 0), (F(1, 2), 1)],
        'sigma: only x_w to x_w': all((sigma[a] == xw) == (a == xw) for a in dom[w]),
        'A forces w = x_w': x[G.pa[v].index(w)] == xw,
        'blind to l': blind,
        '(H4) |dom w| >= 3': len(dom[w]) >= 3,
    }


def check_case(case, rng, budget=8):
    pa, bi, g, d, e, v, x = case
    G = P.ADMG(len(pa), pa, bi)
    i = G.bi.index(e)
    draws = 0
    for eps in (F(1, 10), F(1, 1000)):
        for _ in range(budget):
            m1, m2 = O.w4_models(G, g, d, rng, eps, i, v, x)
            draws += 1
            base, alt = read_base(G, i, v, m1)
            (L1, L2), w, xw, sigma = lean_models(G, i, v, x, m1.dom, m1.lat, base, alt, eps)
            assert same_models(G, L1, m1) and same_models(G, L2, m2), \
                f'the Lean construction differs from w4_models: {case}'
            hyp = hyp_holds(G, i, v, w, xw, sigma, m1.dom, m1.lat, base, alt, x)
            assert all(hyp.values()), f'a hypothesis fails: {case} {hyp}'
            ok, why, c1, c2 = O.verify_pair(L1, L2, g, d)
            if ok:
                return draws, eps, c1, c2
            assert why != 'P* differs', f'P* differs: {case}'
    return draws, None, None, None


def smallest_example():
    """Examples/W4Smallest.lean: V0 -> V1, l = V0 <-> V1 (latent 3 there), V0 <-> V2
    (latent 4); every value set {0,..,3}; deterministic base equations."""
    pa, bi, g, d, e, v, x = CASES[0]
    G = P.ADMG(len(pa), pa, bi)
    dom = [tuple(range(4))] * 3
    lat = [[(F(1, 2), 1), (F(1, 2), 0)], [(F(1, 2), 0), (F(1, 2), 1)]]
    base = [[(F(1), lambda a, u: 0 if u[1] == 0 else 2)],     # V0, reads L02
            [(F(1), lambda a, u: 0)],                         # V1
            [(F(1), lambda a, u: 0 if u[0] == 0 else 1)]]     # V2, reads L02
    alt = [lambda a, u: 1]
    sigma = {0: 2, 1: 1, 2: 0, 3: 3}                          # sigmaW
    (A, B), *_ = lean_models(G, G.bi.index(e), v, x, dom, lat, base, alt, F(0), sigma)
    out = []
    for M in (A, B):
        out.append((M.prob(d), M.prob(g + d) / M.prob(d)))
    return A.interventional() == B.interventional(), out


def replay():
    rows = [r for r in O.d9_rows()] + O.small_rows(random.Random(O.SEED + 2))
    wrng, hits, deciders = random.Random(O.SEED + 1), [], {}
    for r in rows:
        G, g, d = r['G'], r['g'], r['d']
        D = deciders.setdefault((tuple(G.pa), tuple(G.bi)), O.Decider(G))
        verdict, how, pair, _ = D.decide(g, d)
        if verdict == 'NO':
            wit = O.find_witness(D, g, d, pair, wrng)
            if wit and wit[0] == 'W4':
                hits.append((list(G.pa), list(G.bi), g, d, wit[1]))
    return hits


def main():
    rng = random.Random(O.SEED + 11)
    print(f'{len(CASES)} W4 cases of D12')
    for case in CASES:
        draws, eps, c1, c2 = check_case(case, rng)
        print('   ', case[:4], f'W4 at edge {case[4]}, vertex {case[5]}, argument {case[6]}')
        print(f'        {draws} draws, Lean construction = w4_models in each, W4.Hyp holds;',
              f'witness at eps {eps}: {c1} vs {c2}' if eps else 'no witness in the budget')
    same, vals = smallest_example()
    print('Examples/W4Smallest.lean, without noise: P* equal:', same)
    for name, (pd, c) in zip(('model false', 'model true'), vals):
        print(f'    {name}: P(delta) = {pd}, P(gamma | delta) = {c}')
    assert same and vals == [(F(1, 4), F(1)), (F(1, 4), F(0))]
    if '--replay' in sys.argv:
        hits = replay()
        want = [(c[0], c[1], c[2], c[3],
                 f'edge {c[4]}, vertex {c[5]}, argument {c[6]}') for c in CASES]
        got = [(list(map(tuple, h[0])), list(h[1]), h[2], h[3], h[4]) for h in hits]
        print('replay of D12: the W4 cases are CASES:', got == want, f'({len(hits)})')
        assert got == want
    print('every check passed')


if __name__ == '__main__':
    main()
