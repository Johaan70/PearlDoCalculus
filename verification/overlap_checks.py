"""Checks for item 1 of docs/design-phase2.md: queries whose X, Y and W overlap.
December 2026, unit 1 of phase 2.

The functions below transcribe the Lean definitions literally, on bitmasks:

  IdAlgo.ancIn, ccIn, identifyN, identifyTop, idCheck   (as in exo_checks.py)
  DoCalculus.cutIn, cutOut                              (edges into / out of a set removed)
  DAG.DSeparated                                        (walks; the end points never block)
  Idc.Movable, moveRound, movedSet, idcCheck
  ADMG.idcCheckN = idcCheck X (Y \\ (X ∪ W)) (W \\ X)  (the normalized check)

d-separation is decided by a ball over (vertex, direction) states. A walk from x is open
when every interior non-collider is outside Z and every interior collider is an ancestor
of Z (Z included); the end points are not tested, and x is never separated from itself
(the walk `nil`). This is `DAG.DSeparated` (`DSeparation.lean`), equal to the path form
`DSeparatedPath` used by `Idc.Movable` (`DAG.dsepPath_iff_dsep`).

Claims checked:
  A. idCheck G U X Y = idCheck G U X (Y \\ X), for observed X and Y   (idCheck_sdiff)
  B. idcCheck G U X Y W = idcCheck G U X Y (W \\ X), for observed X, Y, W with Y disjoint
     from X ∪ W                                                     (idcCheck_sdiff_X)
  C. counted, not claimed: the queries with Y ∩ X or Y ∩ W nonempty where the raw check
     idcCheck differs from the normalized check idcCheckN (the example ovG of the note).

Sections:
  1. every DAG with n <= 4 vertices, every latent set of at most 2 vertices (latents may
     have parents), every X, Y, W of observed vertices (all overlaps);
  2. random DAGs with 5 and 6 vertices, every query;
  3. the Lean comparison: `--lean-file FILE` writes the instances of `lean_sample` as a Lean
     file that evaluates `IdAlgo.idCheck` and `Computable.idcCheckC`; `--lean OUTPUT`
     compares the output of `lake env lean FILE` with the Python answers.

Run with: python3 verification/overlap_checks.py   (about 3 minutes)
The output of December 2026 is in verification/overlap_checks_output.txt.
"""

import itertools
import random
import sys


def popcount(m):
    return bin(m).count("1")


def members(m, n):
    return [v for v in range(n) if (m >> v) & 1]


class Graph:
    """A DAG on 0 .. n-1 with edges going up; pa[v], ch[v] are bitmasks."""

    def __init__(self, n, edges):
        self.n = n
        self.edges = list(edges)
        self.pa = [0] * n
        self.ch = [0] * n
        for (a, b) in edges:
            self.pa[b] |= 1 << a
            self.ch[a] |= 1 << b


def cut_in(G, X):
    """DoCalculus.cutIn: the edge u -> v stays when v is not in X."""
    return Graph(G.n, [(a, b) for (a, b) in G.edges if not (X >> b) & 1])


def cut_out(G, S):
    """DoCalculus.cutOut: the edge u -> v stays when u is not in S."""
    return Graph(G.n, [(a, b) for (a, b) in G.edges if not (S >> a) & 1])


# ---- the ID check ----------------------------------------------------------------------

def anc_in(G, T, C):
    A = C
    for _ in range(popcount(T)):
        out = A
        for v in members(T, G.n):
            if G.ch[v] & A:
                out |= 1 << v
        A = out
    return A


def cc_in(G, U, T, C):
    B = C
    for _ in range(popcount(T)):
        out = B
        for w in members(T, G.n):
            if (G.pa[w] & B & U) or ((U >> w) & 1 and G.ch[w] & B):
                out |= 1 << w
        B = out
    return B


def identify_top(G, U, D):
    univ = (1 << G.n) - 1
    n, T, C = G.n + 1, cc_in(G, U, univ, D), D
    while True:
        if n == 0:
            return False
        A = anc_in(G, T, C)
        if A == C:
            return True
        if A == T:
            return False
        T = cc_in(G, U, A, C)
        n -= 1


def id_check(G, U, X, Y):
    univ = (1 << G.n) - 1
    H = cut_in(G, X)
    S = anc_in(H, univ, Y)
    for y in members(S, G.n):
        if (U >> y) & 1 or (X >> y) & 1:
            continue
        if not identify_top(G, U, cc_in(H, U, S, 1 << y)):
            return False
    return True


# ---- d-separation and the IDC check ----------------------------------------------------

def ancestors_of(G, Z):
    A = Z
    while True:
        B = A
        for v in range(G.n):
            if G.ch[v] & A:
                B |= 1 << v
        if B == A:
            return A
        A = B


def reach(G, Z, x):
    """The vertices at the end of an open walk from x given Z (x itself by `nil`)."""
    anZ = ancestors_of(G, Z)
    # state (v, up): v entered from a child; (v, down): v entered from a parent
    seen = set()
    todo = [(p, "up") for p in members(G.pa[x], G.n)] + \
           [(c, "down") for c in members(G.ch[x], G.n)]
    out = 1 << x
    while todo:
        s = todo.pop()
        if s in seen:
            continue
        seen.add(s)
        v, d = s
        out |= 1 << v
        inZ = (Z >> v) & 1
        if d == "up":
            if not inZ:
                todo += [(p, "up") for p in members(G.pa[v], G.n)]
                todo += [(c, "down") for c in members(G.ch[v], G.n)]
        else:
            if not inZ:
                todo += [(c, "down") for c in members(G.ch[v], G.n)]
            if (anZ >> v) & 1:
                todo += [(p, "up") for p in members(G.pa[v], G.n)]
    return out


def dsep_set(G, Z, A, B):
    """SetSound.DSeparatedSet G Z A B: every pair separated."""
    for a in members(A, G.n):
        if reach(G, Z, a) & B:
            return False
    return True


def movable(G, X, Y, M, Wp, w):
    if not (Wp >> w) & 1:
        return False
    H = cut_out(cut_in(G, X | M), 1 << w)
    return dsep_set(H, (X | M) | (Wp & ~(1 << w)), Y, 1 << w)


def moved_set(G, X, Y, W):
    M = 0
    for _ in range(popcount(W)):
        Wp = W & ~M
        R = M
        for w in members(Wp, G.n):
            if movable(G, X, Y, M, Wp, w):
                R |= 1 << w
        M = R
    return M


def idc_check(G, U, X, Y, W):
    M = moved_set(G, X, Y, W)
    return id_check(G, U, X | M, Y | (W & ~M))


def idc_check_n(G, U, X, Y, W):
    return idc_check(G, U, X, Y & ~(X | W), W & ~X)


# ---- the checks ------------------------------------------------------------------------

def all_dags(n):
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    for mask in range(1 << len(pairs)):
        yield Graph(n, [p for k, p in enumerate(pairs) if mask >> k & 1])


def latent_sets(n, kmax=2):
    for k in range(kmax + 1):
        for c in itertools.combinations(range(n), k):
            yield sum(1 << v for v in c)


def check_graph(G, U, stats, examples):
    obs = [v for v in range(G.n) if not (U >> v) & 1]
    # every observed vertex is in any of X, Y, W (8 choices)
    for roles in itertools.product(range(8), repeat=len(obs)):
        X = Y = W = 0
        for v, r in zip(obs, roles):
            if r & 1: X |= 1 << v
            if r & 2: Y |= 1 << v
            if r & 4: W |= 1 << v
        if W == 0:
            stats["A"] += 1
            if id_check(G, U, X, Y) != id_check(G, U, X, Y & ~X):
                examples["A"].append((G.n, G.edges, U, X, Y))
        if Y & (X | W) == 0:
            if X & W:
                stats["B"] += 1
                if idc_check(G, U, X, Y, W) != idc_check(G, U, X, Y, W & ~X):
                    examples["B"].append((G.n, G.edges, U, X, Y, W))
        else:
            stats["C"] += 1
            raw, norm = idc_check(G, U, X, Y, W), idc_check_n(G, U, X, Y, W)
            if raw != norm:
                stats["C_differ"] += 1
                stats["C_raw_" + str(raw)] += 1
                if len(examples["C"]) < 3:
                    examples["C"].append((G.n, G.edges, U, X, Y, W, raw, norm))


def fresh():
    return ({"A": 0, "B": 0, "C": 0, "C_differ": 0, "C_raw_True": 0, "C_raw_False": 0},
            {"A": [], "B": [], "C": []})


def report(label, stats, examples):
    print(f"  {label}:")
    print(f"    A  idCheck(Y) = idCheck(Y \\ X): {stats['A']} queries, "
          f"{len(examples['A'])} counterexamples")
    print(f"    B  idcCheck(W) = idcCheck(W \\ X) when Y misses X ∪ W, X ∩ W nonempty: "
          f"{stats['B']} queries, {len(examples['B'])} counterexamples")
    print(f"    C  Y meets X ∪ W: {stats['C']} queries; raw check differs from the normalized "
          f"one on {stats['C_differ']} (raw no, normalized yes: {stats['C_raw_False']}; "
          f"raw yes, normalized no: {stats['C_raw_True']})")
    for e in examples["A"][:3] + examples["B"][:3]:
        print("    COUNTEREXAMPLE", e)
    for e in examples["C"][:2]:
        print("    example of C:", e)


def section1(nmax=4):
    print("== 1. every DAG with at most", nmax, "vertices, latent sets of at most 2 vertices")
    total = fresh()
    for n in range(1, nmax + 1):
        stats, examples = fresh()
        graphs = 0
        for G in all_dags(n):
            for U in latent_sets(n):
                graphs += 1
                check_graph(G, U, stats, examples)
        report(f"n = {n}, {graphs} graphs with latent sets", stats, examples)
        for k in total[0]:
            total[0][k] += stats[k]
        for k in total[1]:
            total[1][k] += examples[k]
    return total


def section2(seed=2026, counts=((5, 100), (6, 8))):
    print("== 2. random DAGs (seed", seed, ")")
    rng = random.Random(seed)
    total = fresh()
    for n, count in counts:
        stats, examples = fresh()
        for _ in range(count):
            edges = [(i, j) for i in range(n) for j in range(i + 1, n) if rng.random() < 0.45]
            U = sum(1 << v for v in rng.sample(range(n), rng.randint(0, 2)))
            check_graph(Graph(n, edges), U, stats, examples)
        report(f"n = {n}, {count} random graphs", stats, examples)
        for k in total[0]:
            total[0][k] += stats[k]
        for k in total[1]:
            total[1][k] += examples[k]
    return total


# ---- the Lean comparison ---------------------------------------------------------------

OVG = (4, [(0, 1), (0, 2), (1, 2), (1, 3)], 0b1)


def lean_sample(seed=11, count=36):
    """ovG's four queries, and random 4-vertex instances, half with an overlap of Y."""
    rng = random.Random(seed)
    out = [(OVG[0], OVG[1], OVG[2], 0b10, Y, W) for (Y, W) in
           [(0b1000, 0b100), (0b1010, 0b100), (0b1100, 0b100), (0b1000, 0b110)]]
    while len(out) < count:
        n = 4
        edges = [(i, j) for i in range(n) for j in range(i + 1, n) if rng.random() < 0.5]
        U = sum(1 << v for v in rng.sample(range(n), rng.randint(0, 1)))
        obs = [v for v in range(n) if not (U >> v) & 1]
        X = Y = W = 0
        for v in obs:
            r = rng.randrange(8)
            X |= (r & 1) << v; Y |= ((r >> 1) & 1) << v; W |= ((r >> 2) & 1) << v
        if Y == 0:
            continue
        out.append((n, edges, U, X, Y, W))
    return out


def lean_set(m, n):
    return "{" + ", ".join(str(v) for v in members(m, n)) + "}" if m else "∅"


def lean_file(sample):
    lines = ["import PearlDoCalculus", "open PearlDoCalculus", ""]
    for i, (n, edges, U, X, Y, W) in enumerate(sample):
        cond = " ∨ ".join(f"(u = {a} ∧ v = {b})" for (a, b) in edges) or "False"
        lines += [f"def g{i} : DAG (Fin {n}) where",
                  f"  edge u v := {cond}",
                  f"  decEdge := fun u v => inferInstanceAs (Decidable ({cond}))",
                  "  rank v := v.val",
                  "  rank_strict_mono := by decide",
                  f"#eval ({i}, IdAlgo.idCheck g{i} {lean_set(U, n)} {lean_set(X, n)} "
                  f"{lean_set(Y, n)}, Computable.idcCheckC g{i} {lean_set(U, n)} "
                  f"{lean_set(X, n)} {lean_set(Y, n)} {lean_set(W, n)})", ""]
    return "\n".join(lines)


def section3(path, sample):
    print("== 3. comparison with Lean")
    got = {}
    for line in open(path):
        line = line.strip()
        if line.startswith("(") and line.endswith(")"):
            i, a, b = [s.strip() for s in line[1:-1].split(",")]
            got[int(i)] = (a == "true", b == "true")
    bad = 0
    for i, (n, edges, U, X, Y, W) in enumerate(sample):
        G = Graph(n, edges)
        py = (id_check(G, U, X, Y), idc_check(G, U, X, Y, W))
        if got.get(i) != py:
            bad += 1
            print("  DIFFERENCE", i, (n, edges, U, X, Y, W), "Lean", got.get(i), "Python", py)
    overl = sum(1 for (_, _, _, X, Y, W) in sample if Y & (X | W))
    print(f"  {len(sample)} instances ({overl} with Y meeting X ∪ W): "
          + ("Lean and Python agree on all" if bad == 0 else f"{bad} differences"))


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--lean-file":
        open(sys.argv[2], "w").write(lean_file(lean_sample()))
    elif len(sys.argv) == 3 and sys.argv[1] == "--lean":
        section3(sys.argv[2], lean_sample())
    else:
        G = Graph(*OVG[:2])
        print("ovG (u=0 latent, x=1, w=2, y=3): raw check",
              [idc_check(G, OVG[2], 0b10, Y, W) for (Y, W) in
               [(0b1000, 0b100), (0b1010, 0b100), (0b1100, 0b100), (0b1000, 0b110)]])
        t1, t2 = section1(), section2()
        bad = sum(len(t[1]["A"]) + len(t[1]["B"]) for t in (t1, t2))
        print("RESULT:", "no counterexample to A or B" if bad == 0 else f"{bad} counterexamples")
