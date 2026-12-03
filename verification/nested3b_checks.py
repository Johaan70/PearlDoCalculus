r"""Checks for docs/design-phase3b.md (December 2026), unit 1 of phase 3b. Run before any
Lean of the phase was written.

Usage: python3 -I verification/nested3b_checks.py verification/
(output: verification/nested3b_checks_output.txt; about two minutes)

A CADMG is (A.fixG(W), W) for an ADMG A from nested_checks.py: every CADMG is of this form.
G^{|W} adds an arc between every two distinct fixed vertices. m-separation is decided by a
ball over (vertex, arrived-with-arrowhead) states, as ADMG.msep_iff_ball does.

  C1  ordered local m-separation: S ancestral with W ⊆ S, t ∈ S random and childless in S:
      t ⊥ S \ (mb(t,S) ∪ {t}) | mb(t,S) in G^{|W}, with mb(t,S) the Markov blanket in G_S;
  C1' fixable t: mb(t) ⊆ nd(t), t ∉ pa(dis(t)), and t ⊥ nd(t) \ (mb(t) ∪ {t}) | mb(t);
  C2  adjacent swap: S ancestral with W ⊆ S, u ≠ v random and childless in S, in different
      districts of G (resp. of G_S): u ⊥ v | S \ {u, v};
  C3  separator: for disjoint X, Y, Z (X, Y nonempty), m-separation in G^{|W} holds iff the
      closure of X under the hyperedges D ∪ pa(D) (D a district of (G_A)^{|W ∩ A},
      A = an(X ∪ Y ∪ Z)), not passing through Z, misses Y;
  C4  the facts lem:permute uses: r ≠ s fixable; same district D: {s} ∪ (mb(s) \ {r}) =
      mb(r), mb_{φ_r G}(s) ⊆ mb(s) \ {r} ⊆ nd_{φ_r G}(s), s fixable in φ_r G;
      different districts: dis and mb of s are the same in φ_r G;
  C5  A8 for finite types: a model on G (latents with parents, binary values) and its
      response-function representation on exo G U have the same observed law and the same
      laws under do(X) for observed X;
  C6  the PR box on the Bell ADMG a -> x <-> y <- b: positive variant, nested Markov (every
      valid sequence, every m-separation), CHSH value above 2, and order invariance;
  C7  canonical district factors (source Lemma 15) and fixing as dropping one chain-rule
      factor (prop:fix-dist-marg), on every kernel of every valid sequence: random
      latent-DAG laws on all ADMGs with 3 vertices and 300 random ADMGs with 4, the PR box
      of C6 and the law of C8;
  C8  a PR box in the Verma ADMG a -> b -> c -> d, b <-> d: positive, nested Markov, order
      invariant, and the inequality of the source's ex:chsh fails.

Mutation tests show that the checks can fail: C3 with hyperedges without parents, C1 with
Markov blankets without parents, C2 without the district condition, C7 on generic positive
laws that are not Markov.
"""
import itertools
import os
import random
import sys
from fractions import Fraction

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.abspath(sys.argv[1]))
import nested_checks as nc  # noqa: E402

ADMG = nc.ADMG


def augW(G, W):
    return ADMG(G.n, list(G.dirs), [tuple(p) for p in G.bis] +
                [(a, b) for a in W for b in W if a < b])


def anc(G, S):
    out, todo = set(S), list(S)
    while todo:
        x = todo.pop()
        for (a, b) in G.dirs:
            if b == x and a not in out:
                out.add(a); todo.append(a)
    return out


def msep(G, Z, X, Y):
    """X and Y m-separated given Z in G (X, Y, Z disjoint)."""
    aZ = anc(G, Z)
    nbrs = {v: [] for v in range(G.n)}       # (w, arrowhead at v, arrowhead at w)
    for (a, b) in G.dirs:
        nbrs[a].append((b, False, True)); nbrs[b].append((a, True, False))
    for p in G.bis:
        a, b = tuple(p)
        nbrs[a].append((b, True, True)); nbrs[b].append((a, True, True))
    for x in X:
        seen = set()
        todo = []
        for (w, hv, hw) in nbrs[x]:
            st = (w, hw)
            if st not in seen:
                seen.add(st); todo.append(st)
        while todo:
            v, into = todo.pop()
            if v in Y:
                return False
            if v == x:
                continue
            for (w, hv, hw) in nbrs[v]:
                collider = into and hv
                ok = (v in aZ) if collider else (v not in Z)
                if ok and (w, hw) not in seen:
                    seen.add((w, hw)); todo.append((w, hw))
    return True


def induced(G, S):
    return ADMG(G.n, [(a, b) for (a, b) in G.dirs if a in S and b in S],
                [tuple(p) for p in G.bis if p <= S])


def mb_in(G, t, S):
    H = induced(G, S)
    d = H.dis(t)
    return (set().union(*[H.pa(v) for v in d]) | d) - {t}


def ancestral_sets(G, n, W):
    for k in range(n + 1):
        for S in itertools.combinations(range(n), k):
            S = set(S)
            if W <= S and anc(G, S) == S:
                yield S


def children(G, v):
    return {b for (a, b) in G.dirs if a == v}


def graph_checks(A, W, st):
    n = A.n
    G = A.fixG(W)
    GW = augW(G, W)
    V = set(range(n)) - W
    anc_sets = list(ancestral_sets(G, n, W))
    # C1
    for S in anc_sets:
        for t in S & V:
            if children(G, t) & S:
                continue
            M = mb_in(G, t, S)
            B = S - M - {t}
            st["C1"] += 1
            if B and not msep(GW, M, {t}, B):
                st["C1 fail"] += 1
    # C1'
    for t in V:
        if not nc.fixable(A, frozenset(W), t):
            continue
        d = G.dis(t)
        mb = (set().union(*[G.pa(v) for v in d]) | d) - {t}
        nd = set(range(n)) - G.desc(t)
        st["C1'"] += 1
        if not mb <= nd or t in set().union(*[G.pa(v) for v in d]):
            st["C1' fail (sets)"] += 1
        B = nd - mb - {t}
        if B and not msep(GW, mb, {t}, B):
            st["C1' fail (msep)"] += 1
    # C2
    for S in anc_sets:
        sinks = [v for v in S & V if not (children(G, v) & S)]
        H = induced(G, S)
        for u, v in itertools.combinations(sinks, 2):
            if v in G.dis(u):
                continue
            st["C2"] += 1
            if not msep(GW, S - {u, v}, {u}, {v}):
                st["C2 fail"] += 1
        for u, v in itertools.combinations(sinks, 2):
            if v in H.dis(u) or v not in G.dis(u):
                continue
            st["C2 (G_S only)"] += 1
            if not msep(GW, S - {u, v}, {u}, {v}):
                st["C2 (G_S only) fail"] += 1
    # C4
    fx = [t for t in V if nc.fixable(A, frozenset(W), t)]

    def mb_of(H, t):
        d = H.dis(t)
        return (set().union(*[H.pa(v) for v in d]) | d) - {t}
    for r, s in itertools.permutations(fx, 2):
        Gr = G.fixG({r})
        st["C4"] += 1
        if s in G.dis(r):
            ok = ({s} | (mb_of(G, s) - {r})) == mb_of(G, r)
            ok &= mb_of(Gr, s) <= mb_of(G, s) - {r}
            ok &= mb_of(G, s) - {r} <= set(range(n)) - Gr.desc(s)
            ok &= nc.fixable(A, frozenset(W | {r}), s)
            if not ok:
                st["C4 fail (same district)"] += 1
        else:
            if Gr.dis(s) != G.dis(s) or mb_of(Gr, s) != mb_of(G, s):
                st["C4 fail (different districts)"] += 1


def sep_closure(G, W, X, Y, Z):
    A = anc(G, X | Y | Z)
    H = augW(induced(G, A), W & A)
    hyper = []
    done = set()
    for v in A:
        if v in done:
            continue
        D = H.dis(v)
        done |= D
        hyper.append(D | set().union(*[G.pa(u) for u in D]))
    L, todo = set(X), list(X)
    while todo:
        x = todo.pop()
        for h in hyper:
            if x in h:
                for w in h - Z:
                    if w not in L:
                        L.add(w); todo.append(w)
    return not (L & Y)


def sep_checks(A, W, st):
    n = A.n
    G = A.fixG(W)
    GW = augW(G, W)
    for lab in itertools.product(range(4), repeat=n):
        X = {v for v in range(n) if lab[v] == 1}
        Y = {v for v in range(n) if lab[v] == 2}
        Z = {v for v in range(n) if lab[v] == 3}
        if not X or not Y or min(X) > min(Y):
            continue
        st["C3"] += 1
        m = msep(GW, Z, X, Y)
        c = sep_closure(G, W, X, Y, Z)
        if m:
            st["C3 msep"] += 1
        if m != c:
            st["C3 fail"] += 1
            if st["C3 fail"] <= 3:
                print("C3 mismatch", A.dirs, A.bis, W, X, Y, Z, m, c)


# ---- C5: A8 for finite types ------------------------------------------------------------

def random_dag(n, rng, pe):
    return [(a, b) for a in range(n) for b in range(a + 1, n) if rng.random() < pe]


def a8_check(n, edges, U, rng, st):
    pa = {v: [a for (a, b) in edges if b == v] for v in range(n)}
    kern = {}
    for v in range(n):
        for cfg in itertools.product((0, 1), repeat=len(pa[v])):
            kern[(v, cfg)] = Fraction(rng.randint(1, 9), 10)

    def kv(v, val, cfg):
        t = kern[(v, cfg)]
        return t if val == 1 else 1 - t
    obs = [v for v in range(n) if v not in U]
    # latent paths: c in latReach(a)
    def latreach(a):
        out, todo = set(), [b for (x, b) in edges if x == a]
        seen = set(todo)
        while todo:
            b = todo.pop()
            out.add(b)
            if b in U:
                for (x, c) in edges:
                    if x == b and c not in seen:
                        seen.add(c); todo.append(c)
        return out
    exo_pa = {c: [a for a in range(n) if c not in U and c in latreach(a)] for c in range(n)}
    Xs = [set()] + [{x} for x in obs] + ([set(obs[:2])] if len(obs) >= 2 else [])
    for X in Xs:
        xval = {x: 1 for x in X}
        # law of M under do(X = 1)
        lawM = {}
        for vals in itertools.product((0, 1), repeat=n):
            w = Fraction(1)
            for v in range(n):
                if v in X:
                    w *= 1 if vals[v] == xval[v] else 0
                else:
                    w *= kv(v, vals[v], tuple(vals[a] for a in pa[v]))
            key = tuple(vals[v] for v in obs)
            lawM[key] = lawM.get(key, 0) + w
        # representation: eps_u : configs of pa(u) -> {0,1}, product law; observed c draws
        # from its G-kernel, with the latent values computed from eps and parents. We check
        # that c reads only its exo-parents.
        lat = sorted(U)
        cfgs = {u: list(itertools.product((0, 1), repeat=len(pa[u]))) for u in lat}
        lawR = {}
        eps_spaces = [list(itertools.product((0, 1), repeat=len(cfgs[u]))) for u in lat]
        for eps_t in itertools.product(*eps_spaces):
            eps = dict(zip(lat, eps_t))
            weps = Fraction(1)
            for u in lat:
                for cfg, val in zip(cfgs[u], eps[u]):
                    weps *= kv(u, val, cfg)
            for ov in itertools.product((0, 1), repeat=len(obs)):
                vals = dict(zip(obs, ov))
                reads = {c: set() for c in obs}

                def latval(u, c):
                    reads[c].add(u)
                    cfg = tuple(vals[a] if a not in U else latval(a, c) for a in pa[u])
                    for a in pa[u]:
                        if a not in U:
                            reads[c].add(a)
                    return eps[u][cfgs[u].index(cfg)]
                w = weps
                for c in obs:
                    if c in X:
                        w *= 1 if vals[c] == xval[c] else 0
                        continue
                    cfg = []
                    for a in pa[c]:
                        if a in U:
                            cfg.append(latval(a, c))
                        else:
                            cfg.append(vals[a]); reads[c].add(a)
                    w *= kv(c, vals[c], tuple(cfg))
                for c in obs:
                    if c not in X and not reads[c] <= set(exo_pa[c]):
                        st["C5 fail (reads)"] += 1
                lawR[ov] = lawR.get(ov, 0) + w
        st["C5"] += 1
        if lawR != lawM:
            st["C5 fail (law)"] += 1


# ---- C6: the PR box ----------------------------------------------------------------------

def bell_checks(st):
    # vertices 0 = a, 1 = b, 2 = x, 3 = y; a -> x, b -> y, x <-> y
    A = ADMG(4, [(0, 2), (1, 3)], [(2, 3)])
    eps = Fraction(1, 10)

    def p(v):
        a, b, x, y = v
        pr = (1 - eps) * (Fraction(1, 2) if (x ^ y) == (a & b) else 0) + eps * Fraction(1, 4)
        return Fraction(1, 4) * pr
    law = {v: p(v) for v in itertools.product((0, 1), repeat=4)}
    st["C6 sum"] = int(sum(law.values()) == 1)

    def corr(a, b):
        return sum(law[(a, b, x, y)] * (1 if x == y else -1)
                   for x in (0, 1) for y in (0, 1)) / Fraction(1, 4)
    chsh = corr(0, 0) + corr(0, 1) + corr(1, 0) - corr(1, 1)
    st["C6 CHSH x10"] = int(abs(chsh) * 10)

    def margk(q, W, S):
        free = [v for v in range(4) if v not in W and v not in S]
        out = {}
        for x in q:
            tot = 0
            for yv in itertools.product((0, 1), repeat=len(free)):
                z = list(x)
                for v, val in zip(free, yv):
                    z[v] = val
                tot += q[tuple(z)]
            out[x] = tot
        return out

    def fixk(W, r, q):
        G = A.fixG(W)
        d = G.dis(r)
        M = (set().union(*[G.pa(t) for t in d]) | d) - {r}
        num, den = margk(q, W, M | {r}), margk(q, W, M)
        return {x: q[x] * den[x] / num[x] for x in q}

    def funof(W, q, X, Y, Z):
        num, den = margk(q, W, X | Y | Z), margk(q, W, Y | Z)
        seen = {}
        for x in q:
            key = tuple(x[v] for v in sorted(X | Z))
            r = num[x] / den[x]
            if seen.setdefault(key, r) != r:
                return False
        return True

    def kindep(W, q, X, Y, Z):
        return (not (X & W) and funof(W, q, X, Y, Z)) or (not (Y & W) and funof(W, q, Y, X, Z))

    kernels = {}
    for k in range(0, 5):
        for seq in itertools.permutations(range(4), k):
            W, q, ok = set(), law, True
            for r in seq:
                if not nc.fixable(A, frozenset(W), r):
                    ok = False
                    break
                q = fixk(W, r, q)
                W = W | {r}
            if not ok:
                continue
            st["C6 sequences"] += 1
            G = augW(A.fixG(W), W)
            for lab in itertools.product(range(4), repeat=4):
                X = {v for v in range(4) if lab[v] == 1}
                Y = {v for v in range(4) if lab[v] == 2}
                Z = {v for v in range(4) if lab[v] == 3}
                if X and Y and msep(G, Z, X, Y):
                    st["C6 m-separations"] += 1
                    if not kindep(W, q, X, Y, Z):
                        st["C6 fail (not nested Markov)"] += 1
            key = frozenset(W)
            if key in kernels and kernels[key] != q:
                st["C6 fail (order)"] += 1
            kernels.setdefault(key, q)


# ---- C7: canonical district factors -----------------------------------------------------

def topo_orders(G, V):
    V = sorted(V)
    for perm in itertools.permutations(V):
        pos = {v: i for i, v in enumerate(perm)}
        if all(pos[a] < pos[b] for (a, b) in G.dirs if a in pos and b in pos):
            yield list(perm)


def fclose(a, b, tol=1e-9):
    return abs(a - b) <= tol * max(1.0, abs(a), abs(b))


def chain_factors(q, n, W, order):
    c = {}
    for i, v in enumerate(order):
        pre = set(order[:i])
        num, den = nc.marg(q, n, W, pre | {v}), nc.marg(q, n, W, pre)
        c[v] = {x: num[x] / den[x] for x in q}
    return c


def check_kernel(A, W, q, st):
    n = A.n
    G = A.fixG(W)
    V = set(range(n)) - W
    dists, done = [], set()
    for v in sorted(V):
        if v not in done:
            D = G.dis(v); done |= D; dists.append(frozenset(D))
    ref = None
    for order in topo_orders(G, V):
        c = chain_factors(q, n, W, order)
        F = {D: {x: 1.0 for x in q} for D in dists}
        for D in dists:
            for x in q:
                for v in D:
                    F[D][x] *= c[v][x]
        st["C7 orders"] += 1
        for x in q:
            prod = 1.0
            for D in dists:
                prod *= F[D][x]
            if not fclose(prod, q[x]):
                st["C7 fail (product)"] += 1; break
        for D in dists:
            keep = set(D) | set().union(*[G.pa(v) for v in D])
            seen = {}
            for x in q:
                key = tuple(x[v] for v in sorted(keep))
                if key in seen and not fclose(seen[key], F[D][x]):
                    st["C7 fail (depends)"] += 1; break
                seen.setdefault(key, F[D][x])
        if ref is None:
            ref = F
        elif any(not fclose(ref[D][x], F[D][x]) for D in dists for x in q):
            st["C7 fail (order)"] += 1
    # fixing a fixable t drops t's factor in a t-friendly order
    base = next(topo_orders(G, V))
    for t in sorted(V):
        if not nc.fixable(A, frozenset(W), t):
            continue
        nd = set(range(n)) - G.desc(t) - W
        order = [v for v in base if v in nd] + [t] + [v for v in base if v not in nd and v != t]
        if order not in list(topo_orders(G, V)):
            st["C7 fail (friendly order)"] += 1; continue
        c = chain_factors(q, n, W, order)
        qt = nc.fix_kernel(A, frozenset(W), t, q, "mb")
        ct = chain_factors(qt, n, W | {t}, [v for v in order if v != t])
        st["C7 fixings"] += 1
        for x in q:
            prod = 1.0
            for v in order:
                if v != t:
                    prod *= c[v][x]
            if not fclose(prod, qt[x]):
                st["C7 fail (truncation)"] += 1; break
        if any(not fclose(c[v][x], ct[v][x]) for v in order if v != t for x in q):
            st["C7 fail (factors kept)"] += 1


def c7_model(A, rng, st):
    _, _, m, arcs = nc.canon(A)
    p, _ = nc.random_model(A, rng, arcs, m)
    c7_law(A, p, st)


def c7_law(A, p, st):
    for k in range(A.n):
        for R in itertools.combinations(range(A.n), A.n - k):
            for s in nc.valid_seqs(A, frozenset(R)):
                check_kernel(A, set(s), nc.fix_seq(A, s, p, "mb"), st)


def c7_checks(st):
    rng = random.Random(7)
    for A in nc.all_admgs(3):
        c7_model(A, rng, st)
    pairs = list(itertools.combinations(range(4), 2))
    for _ in range(300):
        A = ADMG(4, [p for p in pairs if rng.random() < 0.5],
                 [p for p in pairs if rng.random() < 0.4])
        c7_model(A, rng, st)
    eps = 0.1
    law = {}
    for v in itertools.product((0, 1), repeat=4):
        a, b, x, y = v
        law[v] = 0.25 * ((1 - eps) * (0.5 if (x ^ y) == (a & b) else 0) + eps * 0.25)
    c7_law(ADMG(4, [(0, 2), (1, 3)], [(2, 3)]), law, st)


# ---- C8: a PR box in the Verma ADMG --------------------------------------------------------

VERMA = ADMG(4, [(0, 1), (1, 2), (2, 3)], [(1, 3)])


def verma_pr_law():
    eps = Fraction(1, 10)
    pcb = {0: Fraction(3, 10), 1: Fraction(7, 10)}     # p(c = 1 | b)

    def q(b, d, a, c):
        return (1 - eps) * (Fraction(1, 2) if (b ^ d) == (a & c) else 0) + eps * Fraction(1, 4)
    return {(a, b, c, d): Fraction(1, 2) * (pcb[b] if c == 1 else 1 - pcb[b]) * q(b, d, a, c)
            for (a, b, c, d) in itertools.product((0, 1), repeat=4)}


def exact_margk(q, W, S):
    free = [v for v in range(4) if v not in W and v not in S]
    out = {}
    for x in q:
        tot = 0
        for yv in itertools.product((0, 1), repeat=len(free)):
            z = list(x)
            for v, val in zip(free, yv):
                z[v] = val
            tot += q[tuple(z)]
        out[x] = tot
    return out


def verma_checks(st):
    A = VERMA
    law = verma_pr_law()
    st["C8 sum is 1"] = int(sum(law.values()) == 1)
    st["C8 positive"] = int(all(v > 0 for v in law.values()))

    def fixk(W, r, q):
        G = A.fixG(W); d = G.dis(r)
        M = (set().union(*[G.pa(t) for t in d]) | d) - {r}
        num, den = exact_margk(q, W, M | {r}), exact_margk(q, W, M)
        return {x: q[x] * den[x] / num[x] for x in q}

    def funof(W, q, X, Y, Z):
        num, den = exact_margk(q, W, X | Y | Z), exact_margk(q, W, Y | Z)
        seen = {}
        for x in q:
            key = tuple(x[v] for v in sorted(X | Z))
            if seen.setdefault(key, num[x] / den[x]) != num[x] / den[x]:
                return False
        return True

    def kindep(W, q, X, Y, Z):
        return (not (X & W) and funof(W, q, X, Y, Z)) or (not (Y & W) and funof(W, q, Y, X, Z))
    kernels = {}
    for k in range(5):
        for seq in itertools.permutations(range(4), k):
            W, q, ok = set(), law, True
            for r in seq:
                if not nc.fixable(A, frozenset(W), r):
                    ok = False; break
                q = fixk(W, r, q); W = W | {r}
            if not ok:
                continue
            st["C8 sequences"] += 1
            G = augW(A.fixG(W), W)
            for lab in itertools.product(range(4), repeat=4):
                X = {v for v in range(4) if lab[v] == 1}
                Y = {v for v in range(4) if lab[v] == 2}
                Z = {v for v in range(4) if lab[v] == 3}
                if X and Y and msep(G, Z, X, Y):
                    st["C8 m-separations"] += 1
                    if not kindep(W, q, X, Y, Z):
                        st["C8 fail (not nested Markov)"] += 1
            key = frozenset(W)
            if key in kernels and kernels[key] != q:
                st["C8 fail (order)"] += 1
            kernels.setdefault(key, q)
    # the source's inequality (ex:chsh), q24 = the kernel after fixing a and c
    q24 = kernels[frozenset({0, 2})]

    def qq(b0, d0, a, c):
        return sum(q24[(a, b, c, d)] for b in (0, 1) for d in (0, 1)
                   if (b0 is None or b == b0) and (d0 is None or d == d0))
    vals = []
    for x1, x3 in itertools.product((0, 1), repeat=2):
        vals.append(qq(0, None, x1, x3) + qq(None, 0, x1, x3) + qq(0, 0, 1 - x1, 1 - x3)
                    - qq(0, 0, x1, x3) - qq(0, 0, x1, 1 - x3) - qq(0, 0, 1 - x1, x3))
    print("C8 ex:chsh values:", [str(v) for v in vals],
          "violated:", any(v < 0 or v > 1 for v in vals))
    st["C8 ex:chsh violated"] = int(any(v < 0 or v > 1 for v in vals))
    c7_law(A, {k: float(v) for k, v in law.items()}, st)


# ---- mutation tests ------------------------------------------------------------------------

def mutation_tests():
    global sep_closure, mb_in
    orig = sep_closure

    def sep_nopa(G, W, X, Y, Z):
        A = anc(G, X | Y | Z); H = augW(induced(G, A), W & A)
        hyper = [H.dis(v) for v in A]
        L, todo = set(X), list(X)
        while todo:
            x = todo.pop()
            for h in hyper:
                if x in h:
                    for w in h - Z:
                        if w not in L:
                            L.add(w); todo.append(w)
        return not (L & Y)
    from collections import Counter
    print("mutation tests (each must report failures; the C3 mismatch lines are the mutant's):")
    sep_closure = sep_nopa
    st = Counter()
    for A in nc.all_admgs(3):
        for k in range(4):
            for W in itertools.combinations(range(3), k):
                sep_checks(A, set(W), st)
    sep_closure = orig
    print("mutant C3 (hyperedges without parents), failures:", st["C3 fail"])
    orig_mb = mb_in
    mb_in = lambda G, t, S: induced(G, S).dis(t) - {t}  # noqa: E731
    st = Counter()
    for A in nc.all_admgs(3):
        for k in range(4):
            for W in itertools.combinations(range(3), k):
                graph_checks(A, set(W), st)
    mb_in = orig_mb
    print("mutant C1 (Markov blanket without parents), failures:", st["C1 fail"])
    fails = 0
    for A in nc.all_admgs(3):
        for k in range(4):
            for W in itertools.combinations(range(3), k):
                W = set(W); G = A.fixG(W); GW = augW(G, W); V = set(range(3)) - W
                for S in ancestral_sets(G, 3, W):
                    sinks = [v for v in S & V if not (children(G, v) & S)]
                    for u, v in itertools.combinations(sinks, 2):
                        if v in G.dis(u) and not msep(GW, S - {u, v}, {u}, {v}):
                            fails += 1
    print("mutant C2 (same-district sink pairs), m-connected:", fails)
    st = Counter()
    rng = random.Random(3)
    pairs = list(itertools.combinations(range(4), 2))
    for _ in range(100):
        A = ADMG(4, [p for p in pairs if rng.random() < 0.5],
                 [p for p in pairs if rng.random() < 0.4])
        law = {v: rng.uniform(0.1, 1) for v in itertools.product((0, 1), repeat=4)}
        tot = sum(law.values())
        check_kernel(A, set(), {v: w / tot for v, w in law.items()}, st)
    print("mutant C7 (generic positive laws, not Markov):", dict(sorted(st.items())))


def main():
    from collections import Counter
    st = Counter()
    for n in (2, 3, 4):
        for A in nc.all_admgs(n):
            for k in range(n + 1):
                for W in itertools.combinations(range(n), k):
                    graph_checks(A, set(W), st)
                    if n <= 3:
                        sep_checks(A, set(W), st)
        print("n =", n, dict(st), flush=True)
    rng = random.Random(20261203)
    pairs5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    for _ in range(3000):
        A = ADMG(4, [p for p in itertools.combinations(range(4), 2) if rng.random() < 0.5],
                 [p for p in itertools.combinations(range(4), 2) if rng.random() < 0.4])
        W = {v for v in range(4) if rng.random() < 0.3}
        sep_checks(A, W, st)
    for _ in range(600):
        A = ADMG(5, [p for p in pairs5 if rng.random() < 0.45],
                 [p for p in pairs5 if rng.random() < 0.35])
        W = {v for v in range(5) if rng.random() < 0.3}
        graph_checks(A, W, st)
        sep_checks(A, W, st)
    print("random 4 and 5:", dict(st), flush=True)
    for _ in range(150):
        n = rng.choice((3, 4, 5))
        edges = random_dag(n, rng, 0.5)
        U = {v for v in range(n) if rng.random() < 0.4 and any(b == v for (_, b) in edges)}
        if not U or len(U) == n:
            continue
        if any(len([a for (a, b) in edges if b == u]) > 2 for u in U):
            continue
        a8_check(n, edges, U, rng, st)
    bell_checks(st)
    c4 = Counter()
    for A in nc.all_admgs(4):
        for k in range(5):
            for W in itertools.combinations(range(4), k):
                sep_checks(A, set(W), c4)
    print("C3 exhaustive on 4 vertices:", dict(c4), flush=True)
    c7_checks(st)
    verma_checks(st)
    print("final:", dict(sorted(st.items())))
    print("failures:", sum(v for k, v in st.items() if "fail" in k) + c4["C3 fail"])
    mutation_tests()


if __name__ == "__main__":
    main()
