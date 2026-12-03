"""Exhaustive check of A5 of docs/design-admg.md: the ID check gives the same answer on a
DAG G with latents U (which may have parents) and on its exogenous form exo G U.
December 2026, unit 2 of the phase.

The functions below transcribe the Lean definitions literally, on bitmasks:

  IdAlgo.ancStep, ancIn   (|T| iterations of one step towards the ancestors inside T)
  IdAlgo.ccStep, ccIn     (|T| iterations of one latent step inside T)
  IdAlgo.identifyN, identifyTop (fuel |V| + 1), IdAlgo.idCheck
  DoCalculus.cutIn        (the edges into X removed)
  ADMG.latReach, ADMG.exo (ADMG/Projection.lean)

Vertices are 0 .. n-1 and every edge goes up, as in the graphs of `lake exe idcheck`.

Sections:
  1. every DAG with n <= 5 vertices, every latent set of at most 3 vertices in which some
     latent has a parent (otherwise exo G U has the edges of G, ADMG.exo_edge_of_root),
     every intervention X and every outcome Y != {} of observed vertices; X and Y may
     overlap (A5 does not need them disjoint);
  2. random graphs with 6 and 7 vertices, under the same conditions;
  3. the Lean comparison: the instances in `lean_sample` are written to a Lean file that
     evaluates `IdAlgo.idCheck` on G and on `ADMG.exo G U` with the library; the script
     compares the answers with the Python ones when run with the argument --lean FILE
     (see the end).

Run with: python3 verification/exo_checks.py   (about 7 minutes)
The output of December 2026 is in verification/exo_checks_output.txt.
"""

import itertools
import random
import sys


def popcount(m):
    return bin(m).count("1")


class Graph:
    """A DAG on 0 .. n-1 with edges going up; pa[v], ch[v] are bitmasks."""

    def __init__(self, n, edges):
        self.n = n
        self.pa = [0] * n
        self.ch = [0] * n
        for (a, b) in edges:
            self.pa[b] |= 1 << a
            self.ch[a] |= 1 << b

    def edge(self, a, b):
        return (self.ch[a] >> b) & 1 == 1


def cut_in(G, X):
    """DoCalculus.cutIn: the edge u -> v stays when v is not in X."""
    H = Graph(G.n, [])
    for v in range(G.n):
        if not (X >> v) & 1:
            H.pa[v] = G.pa[v]
    for u in range(G.n):
        H.ch[u] = G.ch[u] & ~X
    return H


def members(m, n):
    return [v for v in range(n) if (m >> v) & 1]


def anc_step(G, T, A):
    """IdAlgo.ancStep: A ∪ {v ∈ T | ∃ a ∈ A, v -> a}."""
    out = A
    for v in members(T, G.n):
        if G.ch[v] & A:
            out |= 1 << v
    return out


def anc_in(G, T, C):
    """IdAlgo.ancIn: |T| steps from C."""
    A = C
    for _ in range(popcount(T)):
        A = anc_step(G, T, A)
    return A


def cc_step(G, U, T, B):
    """IdAlgo.ccStep: B ∪ {w ∈ T | ∃ b ∈ B, (b ∈ U ∧ b -> w) ∨ (w ∈ U ∧ w -> b)}."""
    out = B
    for w in members(T, G.n):
        if (G.pa[w] & B & U) or ((U >> w) & 1 and G.ch[w] & B):
            out |= 1 << w
    return out


def cc_in(G, U, T, C):
    """IdAlgo.ccIn: |T| steps from C."""
    B = C
    for _ in range(popcount(T)):
        B = cc_step(G, U, T, B)
    return B


def identify_n(G, U, n, T, C):
    """IdAlgo.identifyN."""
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


def identify_top(G, U, D):
    """IdAlgo.identifyTop: fuel |V| + 1 from the closure of D in the whole graph."""
    univ = (1 << G.n) - 1
    return identify_n(G, U, G.n + 1, cc_in(G, U, univ, D), D)


def id_check(G, U, X, Y):
    """IdAlgo.idCheck."""
    univ = (1 << G.n) - 1
    H = cut_in(G, X)
    S = anc_in(H, univ, Y)
    for y in members(S, G.n):
        if (U >> y) & 1 or (X >> y) & 1:
            continue
        if not identify_top(G, U, cc_in(H, U, S, 1 << y)):
            return False
    return True


def lat_reach(G, U, a):
    """ADMG.latReach: a first edge a -> b, then steps out of latents."""
    reach = G.ch[a]
    frontier = reach
    while frontier:
        new = 0
        for b in members(frontier & U, G.n):
            new |= G.ch[b]
        frontier = new & ~reach
        reach |= new
    return reach


def exo(G, U):
    """ADMG.exo: a -> c when c is observed and c ∈ latReach G U a."""
    edges = []
    for a in range(G.n):
        r = lat_reach(G, U, a) & ~U
        for c in members(r, G.n):
            edges.append((a, c))
    return Graph(G.n, edges)


def latent_has_parent(G, U):
    return any(G.pa[u] for u in members(U, G.n))


def queries(n, U):
    """Every X ⊆ observed and Y ⊆ observed with Y nonempty."""
    obs = [v for v in range(n) if not (U >> v) & 1]
    subs = []
    for k in range(len(obs) + 1):
        for c in itertools.combinations(obs, k):
            subs.append(sum(1 << v for v in c))
    for X in subs:
        for Y in subs:
            if Y:
                yield X, Y


def check_instance(G, U, stats):
    E = exo(G, U)
    for X, Y in queries(G.n, U):
        a = id_check(G, U, X, Y)
        b = id_check(E, U, X, Y)
        stats["queries"] += 1
        stats["no"] += (not a)
        if a != b:
            return (X, Y, a, b)
    return None


def fmt(G, U, X=None, Y=None):
    es = [(a, b) for a in range(G.n) for b in members(G.ch[a], G.n)]
    s = f"n={G.n} edges={es} U={members(U, G.n)}"
    if X is not None:
        s += f" X={members(X, G.n)} Y={members(Y, G.n)}"
    return s


def all_edges(n):
    return [(a, b) for a in range(n) for b in range(a + 1, n)]


def latent_sets(n, kmax=3):
    for k in range(1, kmax + 1):
        for c in itertools.combinations(range(n), k):
            if k < n:
                yield sum(1 << v for v in c)


def section1(nmax=5):
    print("== 1. every graph with at most", nmax, "vertices")
    for n in range(2, nmax + 1):
        stats = {"graphs": 0, "queries": 0, "no": 0}
        pairs = all_edges(n)
        for mask in range(1 << len(pairs)):
            G = Graph(n, [p for i, p in enumerate(pairs) if (mask >> i) & 1])
            for U in latent_sets(n):
                if not latent_has_parent(G, U):
                    continue
                stats["graphs"] += 1
                bad = check_instance(G, U, stats)
                if bad:
                    X, Y, a, b = bad
                    print("  COUNTEREXAMPLE:", fmt(G, U, X, Y), f"idCheck G = {a}, idCheck exo = {b}")
                    return False
        print(f"  n = {n}: {stats['graphs']} graphs with a latent that has a parent, "
              f"{stats['queries']} queries ({stats['no']} with the answer no): "
              "the two checks agree on all")
    return True


def section2(seed=2026, counts=((6, 10000), (7, 1500))):
    print("== 2. random graphs")
    rng = random.Random(seed)
    for n, count in counts:
        stats = {"graphs": 0, "queries": 0, "no": 0}
        pairs = all_edges(n)
        while stats["graphs"] < count:
            p = rng.choice([0.3, 0.45, 0.6])
            G = Graph(n, [e for e in pairs if rng.random() < p])
            k = rng.randint(1, 3)
            U = sum(1 << v for v in rng.sample(range(n), k))
            if not latent_has_parent(G, U):
                continue
            stats["graphs"] += 1
            bad = check_instance(G, U, stats)
            if bad:
                X, Y, a, b = bad
                print("  COUNTEREXAMPLE:", fmt(G, U, X, Y), f"idCheck G = {a}, idCheck exo = {b}")
                return False
        print(f"  n = {n}: {stats['graphs']} random graphs (seed {seed}), {stats['queries']} "
              f"queries ({stats['no']} with the answer no): the two checks agree on all")
    return True


def lean_sample(seed=7, count=40):
    """Instances for the comparison with Lean: random graphs with 5 or 6 vertices and a
    latent that has a parent, one query each; half of them with the answer no."""
    rng = random.Random(seed)
    out = []
    nos = 0
    while len(out) < count:
        n = rng.choice([5, 6])
        pairs = all_edges(n)
        G = Graph(n, [e for e in pairs if rng.random() < 0.5])
        U = sum(1 << v for v in rng.sample(range(n), rng.randint(1, 2)))
        if not latent_has_parent(G, U):
            continue
        obs = [v for v in range(n) if not (U >> v) & 1]
        if len(obs) < 2:
            continue
        x = rng.choice(obs)
        y = rng.choice([v for v in obs if v != x])
        no = not id_check(G, U, 1 << x, 1 << y)
        if no and nos >= count // 2 or not no and len(out) - nos >= count - count // 2:
            continue
        nos += no
        out.append((G, U, 1 << x, 1 << y))
    return out


def lean_file(sample):
    """A Lean file that prints idCheck on G and on exo G U for each instance."""
    lines = ["import PearlDoCalculus.ADMG.Projection", "",
             "open PearlDoCalculus ADMG", ""]
    for i, (G, U, X, Y) in enumerate(sample):
        es = [(a, b) for a in range(G.n) for b in members(G.ch[a], G.n)]
        cond = " ∨ ".join(f"(u.val = {a} ∧ v.val = {b})" for a, b in es) or "False"
        lit = lambda m: "{" + ", ".join(str(v) for v in members(m, G.n)) + "}" if m else "∅"
        lines += [
            f"def g{i} : DAG (Fin {G.n}) where",
            f"  edge u v := {cond}",
            f"  decEdge := fun u v => inferInstanceAs (Decidable ({cond}))",
            "  rank v := v.val",
            "  rank_strict_mono := by decide",
            f"#eval IO.println s!\"{i} {{IdAlgo.idCheck g{i} {lit(U)} {lit(X)} {lit(Y)}}} "
            f"{{IdAlgo.idCheck (exo g{i} {lit(U)}) {lit(U)} {lit(X)} {lit(Y)}}}\"",
            ""]
    return "\n".join(lines)


def section3(path):
    print("== 3. comparison with Lean")
    sample = lean_sample()
    expected = {i: (id_check(G, U, X, Y), id_check(exo(G, U), U, X, Y))
                for i, (G, U, X, Y) in enumerate(sample)}
    got = {}
    for line in open(path):
        parts = line.split()
        if len(parts) == 3 and parts[0].isdigit():
            got[int(parts[0])] = (parts[1] == "true", parts[2] == "true")
    ok = len(got) == len(sample) and all(got[i] == expected[i] for i in expected)
    nos = sum(1 for v in expected.values() if not v[0])
    print(f"  {len(sample)} instances ({nos} with the answer no): Lean and Python "
          + ("agree on all" if ok else "DISAGREE"))
    if not ok:
        for i in expected:
            if got.get(i) != expected[i]:
                print("   ", i, fmt(*sample[i]), "python", expected[i], "lean", got.get(i))
    return ok


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--write-lean":
        open(sys.argv[2], "w").write(lean_file(lean_sample()))
    elif len(sys.argv) == 3 and sys.argv[1] == "--lean":
        section3(sys.argv[2])
    else:
        if section1():
            section2()
