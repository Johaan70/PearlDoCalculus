r"""Checks for docs/design-phase3.md: fixing, reachable sets and nested Markov kernels.
December 2026, unit 1 of phase 3. Run before any Lean was written for the phase.

The fixing operations are transcribed from the source (Richardson, Evans, Robins and
Shpitser 2023, arXiv 1701.06686), on ADMGs given by directed edges (a, b), a < b, and
arcs {a, b}:

  fixG W        drop the directed edges into W and the arcs at W
  fixable W r   r not in W, and desc(r) ∩ dis(r) = {r} in fixG W
  reachable R   a valid fixing sequence for V \ R exists
  fix_kernel    the paper's φ_r(q) = q / q(x_r | x_mb(r))  ("mb", the definition)
                or q / q(x_r | x_nd(r))                   ("nd", prop:fix-with-mb)

IdAlgo.idCheck and identifyTop come from overlap_checks.py, which phase 2 compared with
Lean. An ADMG is read as its canonical DAG: one latent root per arc, numbered first.

Claims checked:
  G1. greedy reachability (fix any fixable vertex outside R until none is left) equals
      exhaustive search over fixing sequences;
  G2. idCheck on the canonical DAG = every district of A_{Y*} is reachable, where Y* is
      the set of ancestors of Y in A restricted to V \ X;
  G3. for every call identifyTop(canon, U, D) made by idCheck: the observed part of D is
      the district of y in A_{Y*}, and identifyTop says yes exactly when it is reachable;
  G4. a reachable S has all districts of A_S reachable; the converse fails (counted, with
      the first example: the front door, S = {m, y});
  K1. random latent-DAG models, binary values: for every reachable R and every valid
      sequence, the fixed kernel equals Tian's Q[R], under both definitions;
  K2. the Verma ADMG a -> b -> c -> d, b <-> d (Verma.vG projected; the paper's graph has
      the extra edge a -> c): the fixable vertices and valid sequences; the order <a,c,b>
      gives Σ_b P(b|a) P(d|a,b,c) for every positive law, under both definitions;
      <c,a,b> does so on the paper's graph under mb only, and on ours only on the model;
      the phase-2 law M' (u, a, b, c fair coins, d = a w.p. 3/4) and the order-dependence
      off the model (the laws of fix_order_matters);
  K3. the paper's example two_fix: the valid sequences for {1, 3, 4}, and <4,3,1>, <3,4,1>
      give the same kernel, Q[{2,5}], on a latent-DAG model;
  K4. idCheck and the fixing reading agree on P(d | do(b)) in the Verma ADMG.

Run with: python3 verification/nested_checks.py   (about 2 minutes)
The output of December 2026 is in verification/nested_checks_output.txt.
"""
import itertools
import random
import sys

import os

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import overlap_checks as oc  # noqa: E402


# ---- ADMGs ------------------------------------------------------------------------------

class ADMG:
    def __init__(self, n, dirs, bis):
        self.n = n
        self.dirs = set(dirs)          # (a, b), a < b
        self.bis = set(frozenset(p) for p in bis)

    def fixG(self, W):
        return ADMG(self.n, [(a, b) for (a, b) in self.dirs if b not in W],
                    [tuple(p) for p in self.bis if not (p & W)])

    def pa(self, v):
        return {a for (a, b) in self.dirs if b == v}

    def desc(self, v):
        D, todo = {v}, [v]
        while todo:
            x = todo.pop()
            for (a, b) in self.dirs:
                if a == x and b not in D:
                    D.add(b); todo.append(b)
        return D

    def dis(self, v):
        D, todo = {v}, [v]
        while todo:
            x = todo.pop()
            for p in self.bis:
                if x in p:
                    (y,) = p - {x}
                    if y not in D:
                        D.add(y); todo.append(y)
        return D


def fixable(A, W, r):
    if r in W:
        return False
    G = A.fixG(W)
    return G.desc(r) & G.dis(r) == {r}


def reach_greedy(A, R):
    W = set()
    while True:
        cand = [r for r in range(A.n) if r not in R and fixable(A, frozenset(W), r)]
        if not cand:
            return len(W) == A.n - len(R)
        W.add(cand[0])


def reach_exhaustive(A, R):
    target = frozenset(range(A.n)) - R
    seen, todo = {frozenset()}, [frozenset()]
    while todo:
        W = todo.pop()
        if W == target:
            return True
        for r in target - W:
            if fixable(A, W, r) and (W | {r}) not in seen:
                seen.add(W | {r}); todo.append(W | {r})
    return False


def valid_seqs(A, R):
    target = frozenset(range(A.n)) - R

    def go(W, seq):
        if W == target:
            yield list(seq); return
        for r in sorted(target - W):
            if fixable(A, W, r):
                yield from go(W | {r}, seq + [r])
    yield from go(frozenset(), [])


def canon(A):
    """Latents 0..m-1 (one per arc, roots), observed m..m+n-1."""
    arcs = sorted(tuple(sorted(p)) for p in A.bis)
    m = len(arcs)
    edges = [(a + m, b + m) for (a, b) in A.dirs]
    for k, (a, b) in enumerate(arcs):
        edges += [(k, a + m), (k, b + m)]
    return oc.Graph(m + A.n, edges), (1 << m) - 1, m, arcs


def all_admgs(n):
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    for dm in range(1 << len(pairs)):
        for bm in range(1 << len(pairs)):
            yield ADMG(n, [p for k, p in enumerate(pairs) if dm >> k & 1],
                       [p for k, p in enumerate(pairs) if bm >> k & 1])


def ystar(A, X, Y):
    S = set(Y)
    changed = True
    while changed:
        changed = False
        for (a, b) in A.dirs:
            if b in S and a not in S and a not in X:
                S.add(a); changed = True
    return S


def districts_in(A, S):
    sub = ADMG(A.n, [], [tuple(p) for p in A.bis if p <= S])
    out = []
    for v in sorted(S):
        d = frozenset(sub.dis(v))
        if d not in out:
            out.append(d)
    return out


def fix_id_check(A, X, Y):
    S = ystar(A, X, Y)
    return all(reach_greedy(A, D) for D in districts_in(A, S))


def graph_checks(A, stats):
    n = A.n
    for k in range(1, n + 1):
        for R in itertools.combinations(range(n), k):
            R = frozenset(R)
            g, e = reach_greedy(A, R), reach_exhaustive(A, R)
            stats["G1"] += 1
            if g != e:
                stats["G1 fail"] += 1
    G, U, m, _ = canon(A)
    for assign in itertools.product(range(3), repeat=n):
        X = frozenset(v for v in range(n) if assign[v] == 1)
        Y = frozenset(v for v in range(n) if assign[v] == 2)
        if not Y:
            continue
        Xm = sum(1 << (v + m) for v in X)
        Ym = sum(1 << (v + m) for v in Y)
        a, b = oc.id_check(G, U, Xm, Ym), fix_id_check(A, X, Y)
        stats["G2"] += 1
        if a != b:
            stats["G2 fail"] += 1
            if stats["G2 fail"] <= 3:
                print("G2 mismatch", A.dirs, A.bis, X, Y, a, b)
        # G3: the calls identifyTop makes
        H = oc.cut_in(G, Xm)
        univ = (1 << G.n) - 1
        S = oc.anc_in(H, univ, Ym)
        Ys = ystar(A, X, Y)
        for y in oc.members(S, G.n):
            if (U >> y) & 1 or (Xm >> y) & 1:
                continue
            D = oc.cc_in(H, U, S, 1 << y)
            Dobs = frozenset(v - m for v in oc.members(D, G.n) if v >= m)
            dist = [d for d in districts_in(A, Ys) if (y - m) in d][0]
            stats["G3"] += 1
            if Dobs != dist:
                stats["G3 district fail"] += 1
            if oc.identify_top(G, U, D) != reach_greedy(A, Dobs):
                stats["G3 fail"] += 1


# ---- kernels ------------------------------------------------------------------------------

def assigns(n):
    return list(itertools.product((0, 1), repeat=n))


def marg(q, n, W, S):
    """q(x_{S ∩ V} | x_W) as a function of full x: sum over the random vertices outside S."""
    free = [v for v in range(n) if v not in W and v not in S]
    out = {}
    for x in assigns(n):
        tot = 0.0
        for y in itertools.product((0, 1), repeat=len(free)):
            z = list(x)
            for v, val in zip(free, y):
                z[v] = val
            tot += q[tuple(z)]
        out[x] = tot
    return out


def fix_kernel(A, W, r, q, mode):
    G = A.fixG(W)
    if mode == "mb":
        d = G.dis(r)
        M = set().union(*[G.pa(t) for t in d]) | (d - {r})
        M -= {r}
    else:
        M = set(range(A.n)) - G.desc(r)
    num, den = marg(q, A.n, W, M | {r}), marg(q, A.n, W, M)
    return {x: q[x] / (num[x] / den[x]) for x in assigns(A.n)}


def fix_seq(A, seq, p, mode):
    W, q = frozenset(), p
    for r in seq:
        q = fix_kernel(A, W, r, q, mode)
        W = W | {r}
    return q


def random_model(A, rng, arcs, m):
    """Binary latents (one per arc) and binary observed; returns p and a Q function."""
    lat = [rng.uniform(0.2, 0.8) for _ in arcs]
    lat_of = {v: [k for k, (a, b) in enumerate(arcs) if v in (a, b)] for v in range(A.n)}
    pas = {v: sorted(A.pa(v)) for v in range(A.n)}
    table = {}
    for v in range(A.n):
        for key in itertools.product((0, 1), repeat=len(pas[v]) + len(lat_of[v])):
            table[(v, key)] = rng.uniform(0.1, 0.9)

    def pv(v, x, u):
        key = tuple(x[a] for a in pas[v]) + tuple(u[k] for k in lat_of[v])
        t = table[(v, key)]
        return t if x[v] == 1 else 1 - t

    def Q(R, x):
        ks = sorted({k for v in R for k in lat_of[v]})
        tot = 0.0
        for uv in itertools.product((0, 1), repeat=len(ks)):
            u = dict(zip(ks, uv))
            w = 1.0
            for k in ks:
                w *= lat[k] if u[k] == 1 else 1 - lat[k]
            for v in R:
                w *= pv(v, x, u)
            tot += w
        return tot

    p = {x: Q(range(A.n), x) for x in assigns(A.n)}
    return p, Q


def close(a, b, tol=1e-9):
    return all(abs(a[x] - b[x]) < tol for x in a)


def kernel_checks(A, rng, stats):
    _, _, m, arcs = canon(A)
    p, Q = random_model(A, rng, arcs, m)
    for k in range(1, A.n + 1):
        for R in itertools.combinations(range(A.n), k):
            R = frozenset(R)
            seqs = list(valid_seqs(A, R))
            if not seqs:
                continue
            q_R = {x: Q(R, x) for x in assigns(A.n)}
            for s in seqs:
                kmb, knd = fix_seq(A, s, p, "mb"), fix_seq(A, s, p, "nd")
                stats["K1"] += 1
                if not close(kmb, q_R):
                    stats["K1 mb fail"] += 1
                if not close(knd, q_R):
                    stats["K1 nd fail"] += 1


def law(n, par):
    """v = xor of the parents in par[v], kept w.p. 3/4; fair coin if par[v] is empty."""
    def pr(x):
        w = 1.0
        for v in range(n):
            if not par.get(v):
                w *= 0.5
            else:
                t = sum(x[a] for a in par[v]) % 2
                w *= 0.75 if x[v] == t else 0.25
        return w
    return {x: pr(x) for x in assigns(n)}


def verma_functional(p):
    def P(fix):
        return sum(v for x, v in p.items() if all(x[i] == b for i, b in fix.items()))

    def f(x):
        a, c, d = x[0], x[2], x[3]
        return sum(P({0: a, 1: b}) / P({0: a}) * P({0: a, 1: b, 2: c, 3: d}) /
                   P({0: a, 1: b, 2: c}) for b in (0, 1))
    return {x: f(x) for x in assigns(4)}


def verma_checks():
    print("K2. Verma ADMG (vertices a b c d)")
    names = "abcd"
    A = ADMG(4, [(0, 1), (1, 2), (2, 3)], [(1, 3)])
    paper = ADMG(4, [(0, 1), (1, 2), (0, 2), (2, 3)], [(1, 3)])
    print("  fixable:", [names[r] for r in range(4) if fixable(A, frozenset(), r)])
    print("  valid sequences for {a,b,c}:",
          ["".join(names[v] for v in s) for s in valid_seqs(A, frozenset({3}))])
    rng = random.Random(9)
    ok = {}
    for trial in range(5):
        pr = {x: rng.uniform(0.05, 1) for x in assigns(4)}
        s = sum(pr.values())
        pr = {x: v / s for x, v in pr.items()}
        vf = verma_functional(pr)
        for gname, G in (("ours", A), ("paper", paper)):
            for seq in ((0, 2, 1), (2, 0, 1)):
                for mode in ("mb", "nd"):
                    key = (gname, "".join(names[v] for v in seq), mode)
                    ok[key] = ok.get(key, True) and close(fix_seq(G, list(seq), pr, mode), vf)
    for key, v in sorted(ok.items()):
        print(f"  generic positive laws, {key[0]} graph, <{key[1]}>, {key[2]}: "
              f"kernel = Verma functional: {v}")
    _, _, m, arcs = canon(A)
    pl, _ = random_model(A, random.Random(7), arcs, m)
    for mode in ("mb", "nd"):
        print(f"  latent-DAG law, <cab>, {mode}: kernel = Verma functional:",
              close(fix_seq(A, [2, 0, 1], pl, mode), verma_functional(pl)))
    pM = law(4, {3: (0,)})        # M': d = a w.p. 3/4
    for mode in ("mb", "nd"):
        k = fix_seq(A, [0, 2, 1], pM, mode)
        print(f"  M', <acb>, {mode}: kernel at a=0, d=0 and a=0, d=1:",
              k[(0, 0, 0, 0)], k[(0, 0, 0, 1)])
        print(f"  M', {mode}: <ac> == <ca>:", close(fix_seq(A, [0, 2], pM, mode),
                                                   fix_seq(A, [2, 0], pM, mode)))
    pX = law(4, {2: (0, 1)})      # c = a xor b w.p. 3/4
    for mode in ("mb", "nd"):
        print(f"  c = a xor b, {mode}: <ac> == <ca>:",
              close(fix_seq(A, [0, 2], pX, mode), fix_seq(A, [2, 0], pX, mode)))
    print("K4. P(d | do(b)) on the Verma ADMG: fixing reading",
          fix_id_check(A, frozenset({1}), frozenset({3})), "idCheck",
          oc.id_check(*canon(A)[:2], 1 << (1 + m), 1 << (3 + m)))


def two_fix_checks():
    # paper's vertices 1..5 -> 0..4: 1->2, 2->3, 1->3, 3->4, 4->5, 2->5, 2<->5, 1<->4
    A = ADMG(5, [(0, 1), (1, 2), (0, 2), (2, 3), (3, 4), (1, 4)], [(1, 4), (0, 3)])
    seqs = [[v + 1 for v in s] for s in valid_seqs(A, frozenset({1, 4}))]
    print("K3. two_fix: valid sequences for {1,3,4}:", seqs)
    _, _, m, arcs = canon(A)
    p, Q = random_model(A, random.Random(3), arcs, m)
    a = fix_seq(A, [3, 2, 0], p, "mb")
    b = fix_seq(A, [2, 3, 0], p, "mb")
    q = {x: Q(frozenset({1, 4}), x) for x in assigns(5)}
    print("  on a latent-DAG model: <4,3,1> == <3,4,1>:", close(a, b),
          " == Q[{2,5}]:", close(a, q))


def g4_checks():
    count = forward_fail = converse_fail = 0
    first = None
    for n in range(1, 5):
        for A in all_admgs(n):
            for k in range(1, n + 1):
                for S in itertools.combinations(range(n), k):
                    S = frozenset(S)
                    dr = all(reach_greedy(A, D) for D in districts_in(A, S))
                    sr = reach_greedy(A, S)
                    count += 1
                    if sr and not dr:
                        forward_fail += 1
                    if dr and not sr:
                        converse_fail += 1
                        if first is None:
                            first = (sorted(A.dirs), sorted(tuple(sorted(p)) for p in A.bis),
                                     sorted(S))
    print(f"G4. {count} sets: reachable but a district not: {forward_fail}; "
          f"districts reachable but the set not: {converse_fail}, first {first}")


def main():
    stats = {k: 0 for k in ("G1", "G1 fail", "G2", "G2 fail", "G3", "G3 fail",
                            "G3 district fail", "K1", "K1 mb fail", "K1 nd fail")}
    for n in range(1, 5):
        for A in all_admgs(n):
            graph_checks(A, stats)
    rng = random.Random(2026)
    pairs5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    for _ in range(300):
        A = ADMG(5, [p for p in pairs5 if rng.random() < 0.4],
                 [p for p in pairs5 if rng.random() < 0.3])
        graph_checks(A, stats)
    print("G1-G3.", {k: v for k, v in stats.items() if k.startswith("G")})
    g4_checks()
    krng = random.Random(11)
    for n in (2, 3, 4):
        graphs = list(all_admgs(n))
        sample = graphs if n < 4 else krng.sample(graphs, 150)
        for A in sample:
            kernel_checks(A, krng, stats)
    print("K1.", {k: v for k, v in stats.items() if k.startswith("K")})
    verma_checks()
    two_fix_checks()


if __name__ == "__main__":
    main()
