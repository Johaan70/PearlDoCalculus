r"""Phase V, unit V2: every computable procedure of the library against an independent
reference (docs/results.md, "Cross-check of the computable procedures").

Usage: python3 -I verification/cross_check.py ROOT [--scale small|ci] [--only a,b,...]
                                                  [--summary FILE] [--timeout SECONDS]

ROOT is the repository (built with `lake build`). For each procedure the script draws
random graphs and queries with a fixed seed, computes the reference answer in Python,
writes one Lean file that evaluates the library's procedure on the same inputs (`#eval`,
`lake env lean`), or runs `lake exe idcheck`, and compares. It prints, per procedure, the
number of cases compared and a PASS or FAIL line, and with --summary appends a Markdown
table to FILE (the job summary in CI). Exit code 0 when every procedure passes.

--scale small: a few cases per procedure (a trial run); ci: the full run.

**The references.** Each is written from the published definition or algorithm, with the
source given at the function; none is translated from the Lean code, except where said:

  dsep      d-separation of sets in a DAG             Pearl (2009), Def. 1.2.3: paths
  msep      m-separation of sets in an ADMG           Richardson (2003), Sec. 2.1: paths
  idcheck   the ID algorithm (identifiability)        Shpitser & Pearl (2008), Fig. 4
  idcC      the IDC algorithm                         Shpitser & Pearl (2006, UAI), Fig. 3
  idcN      IDC on overlapping sets, via the tool     as idcC, after the normalization
                                                      that the meaning of the query gives
  fixing    the ID check read through fixing          Richardson et al. (2023), fixing
                                                      and reachability; Thm 'one-line ID'
  formula   idFormulaS, idcFormulaS, idFormula        the formula's value in random
                                                      positive models against the effect
                                                      computed in the model by do()
  hedge     the hedge witness                         Shpitser & Pearl (2008), Defs 15, 16
  ctfCheck  the counterfactual check                  (1) the symbolic prototype of
                                                      phase4_symbolic.py; (2) ctfID of
                                                      Correa et al. (2021) with binary
                                                      values (phase4_checks.py)
  idStar    ID* (decision)                            SP08 Fig. 12 with minimized
                                                      subscripts (phase4_checks.py)
  idcStar   IDC* (soundness only)                     no two models with the same P*
                                                      differ on P(gamma | delta) when
                                                      IDC* says yes (witness search of
                                                      phase4_idc_reference.py)

Graphs. Observed vertices 0..n-1, directed edges a -> b with a < b, and latent groups:
sets of two or more observed vertices with a common latent parent; the ADMG has an arc
between every two vertices of a group. In Lean the DAG has the observed vertices 0..n-1
and one latent root per group, numbered n, n+1, ... (rank 0, observed v has rank v + 1).
"""
import itertools
import os
import random
import re
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

# ======================================================================= graphs


class Graph:
    """Observed vertices 0..n-1; directed edges (a, b), a < b; latent groups (frozensets of
    observed vertices, each of size >= 2)."""

    def __init__(self, n, D, groups):
        self.n = n
        self.D = sorted(set(D))
        self.groups = [frozenset(g) for g in groups]
        self.B = sorted({(a, b) for g in self.groups for a in g for b in g if a < b})

    def lean_dag(self):
        """(N, edges, ranks, latents) of the DAG with latent roots."""
        N = self.n + len(self.groups)
        es = list(self.D)
        for j, g in enumerate(self.groups):
            es += [(self.n + j, v) for v in sorted(g)]
        rk = [v + 1 for v in range(self.n)] + [0] * len(self.groups)
        return N, es, rk, list(range(self.n, N))

    def __repr__(self):
        return f'G(n={self.n}, D={self.D}, groups={[sorted(g) for g in self.groups]})'


def random_graph(rng, n, pdir=0.4, ngroups=None):
    D = [(a, b) for b in range(n) for a in range(b) if rng.random() < pdir]
    if ngroups is None:
        ngroups = rng.choice([0, 1, 1, 2, 2, 3])
    groups = []
    for _ in range(ngroups):
        k = 3 if n >= 3 and rng.random() < 0.2 else 2
        if n >= k:
            groups.append(rng.sample(range(n), k))
    return Graph(n, D, groups)


def subset(rng, pool, lo, hi):
    pool = list(pool)
    if min(hi, len(pool)) < lo:
        return frozenset()
    k = rng.randint(lo, min(hi, len(pool)))
    return frozenset(rng.sample(pool, k))


# ================================================== reference: graph definitions


def parents(D, v):
    return {a for (a, b) in D if b == v}


def ancestors(D, S):
    """S and every vertex with a directed path into S."""
    out, todo = set(S), list(S)
    while todo:
        v = todo.pop()
        for (a, b) in D:
            if b == v and a not in out:
                out.add(a)
                todo.append(a)
    return out


def descendants(D, v):
    out, todo = {v}, [v]
    while todo:
        u = todo.pop()
        for (a, b) in D:
            if a == u and b not in out:
                out.add(b)
                todo.append(b)
    return out


def paths(edges, x, y):
    """Every simple path from x to y: lists of (vertex, edge) steps; an edge is
    (kind, a, b), kind 'd' for a -> b and 'b' for a <-> b."""
    adj = {}
    for e in edges:
        _, a, b = e
        adj.setdefault(a, []).append((b, e))
        adj.setdefault(b, []).append((a, e))
    out = []

    def go(v, seen, acc):
        if v == y:
            out.append(list(acc))
            return
        for (w, e) in adj.get(v, []):
            if w not in seen:
                acc.append((w, e))
                seen.add(w)
                go(w, seen, acc)
                seen.discard(w)
                acc.pop()
    go(x, {x}, [])
    return out


def head_at(e, m):
    """Does the edge e have an arrowhead at m?"""
    kind, a, b = e
    return kind == 'b' or b == m


def path_open(D, path, x, Z):
    """Pearl (2009), Def. 1.2.3, and Richardson (2003) for mixed graphs: a path is
    blocked by Z if it has a non-collider in Z, or a collider that is not in An(Z)."""
    anZ = ancestors(D, Z)
    prev = x
    for i in range(len(path) - 1):
        m, e_in = path[i]
        _, e_out = path[i + 1]
        collider = head_at(e_in, m) and head_at(e_out, m)
        if collider and m not in anZ:
            return False
        if not collider and m in Z:
            return False
        prev = m
    return True


def sep_ref(D, B, X, Y, Z):
    """X and Y are separated given Z (d-separation when B is empty, m-separation
    otherwise): no open path between a vertex of X and a vertex of Y."""
    edges = [('d', a, b) for (a, b) in D] + [('b', a, b) for (a, b) in B]
    for x in X:
        for y in Y:
            for p in paths(edges, x, y):
                if path_open(D, p, x, Z):
                    return False
    return True


def districts(V, B):
    """The c-components (districts) of the vertices V under the arcs B inside V."""
    V = set(V)
    out = []
    left = set(V)
    while left:
        v = min(left)
        comp, todo = {v}, [v]
        while todo:
            u = todo.pop()
            for (a, b) in B:
                for (s, t) in ((a, b), (b, a)):
                    if s == u and t in V and t not in comp:
                        comp.add(t)
                        todo.append(t)
        out.append(frozenset(comp))
        left -= comp
    return out


def induced(D, B, S):
    return ([(a, b) for (a, b) in D if a in S and b in S],
            [(a, b) for (a, b) in B if a in S and b in S])


# ======================================== reference: the ID and IDC algorithms


def id_ref(V, D, B, Y, X):
    """Shpitser and Pearl (2008, JMLR), Fig. 4, the algorithm ID(y, x, P, G), as a decision:
    True when it returns an expression, False when it throws FAIL."""
    V, Y, X = frozenset(V), frozenset(Y), frozenset(X)
    D, B = induced(D, B, V)
    # line 1
    if not X:
        return True
    # line 2
    A = frozenset(ancestors(D, Y))
    if A != V:
        D2, B2 = induced(D, B, A)
        return id_ref(A, D2, B2, Y, X & A)
    # line 3
    Dx = [(a, b) for (a, b) in D if b not in X]
    W = (V - X) - ancestors(Dx, Y)
    if W:
        return id_ref(V, D, B, Y, X | W)
    # line 4
    CX = districts(V - X, [(a, b) for (a, b) in B if a not in X and b not in X])
    if len(CX) > 1:
        return all(id_ref(V, D, B, S, V - S) for S in CX)
    S = CX[0]
    CG = districts(V, B)
    # line 5
    if CG == [V]:
        return False
    # line 6
    if S in CG:
        return True
    # line 7
    Sp = next(C for C in CG if S < C)
    D2, B2 = induced(D, B, Sp)
    return id_ref(Sp, D2, B2, Y, X & Sp)


def idc_ref(V, D, B, Y, X, W):
    """Shpitser and Pearl (2006, UAI), Fig. 3, IDC(y, x, z, P, G): if some z in Z has
    (Y _||_ z | X, Z \\ {z}) in G_{x-bar, z-underbar}, move z into the intervention;
    otherwise the answer is ID(y u z, x)."""
    for w in sorted(W):
        D2 = [(a, b) for (a, b) in D if b not in X and a != w]
        B2 = [(a, b) for (a, b) in B if a not in X and b not in X]
        if sep_ref(D2, B2, Y, {w}, X | (W - {w})):
            return idc_ref(V, D, B, Y, X | {w}, W - {w})
    return id_ref(V, D, B, Y | W, X)


# =========================================== reference: fixing (Richardson et al.)


def fixable(V, D, B, fixed, r):
    """In the CADMG with random vertices V \\ fixed (no edges into a fixed vertex), r is
    fixable when it is random and de(r) n dis(r) = {r}."""
    if r in fixed:
        return False
    Dc = [(a, b) for (a, b) in D if b not in fixed]
    rand = set(V) - fixed
    Bc = [(a, b) for (a, b) in B if a in rand and b in rand]
    dis = next(C for C in districts(rand, Bc) if r in C)
    return descendants(Dc, r) & dis == {r}


def reachable(V, D, B, R):
    """R is reachable: some sequence of fixings, each fixable when it is done, fixes
    exactly V \\ R. Searched exhaustively over the sets of fixed vertices."""
    V, R = frozenset(V), frozenset(R)
    target = V - R
    seen, todo = {frozenset()}, [frozenset()]
    while todo:
        f = todo.pop()
        if f == target:
            return True
        for r in target - f:
            if fixable(V, D, B, f, r):
                g = f | {r}
                if g not in seen:
                    seen.add(g)
                    todo.append(g)
    return False


def id_fix_ref(V, D, B, X, Y):
    """Richardson et al. (2023), the one-line ID theorem: P(Y | do(X)) is identified exactly
    when every district of G_{Y*} is reachable in G, with Y* the ancestors of Y in
    G_{V \\ X}."""
    rest = set(V) - set(X)
    Dr = [(a, b) for (a, b) in D if a in rest and b in rest]
    ystar = ancestors(Dr, Y)
    Bs = [(a, b) for (a, b) in B if a in ystar and b in ystar]
    return all(reachable(V, D, B, C) for C in districts(ystar, Bs))


# ============================================ reference: hedges (SP08, Defs 15, 16)


def is_c_forest(D, B, S, R):
    """Shpitser and Pearl (2008), Def. 15, on vertex sets: S, with some of the edges of G
    inside it, is an R-rooted C-forest: a C-component (connected by the arcs inside S) in
    which every vertex has at most one child and R is the set of vertices without a child.
    Directed edges may be dropped, so this holds exactly when R is a nonempty subset of S,
    S is one C-component, and every vertex of S has a directed path inside S to a vertex of
    R (keep one edge of such a path at every vertex outside R, and none at R)."""
    if not R or not R <= S:
        return False
    Bs = [(a, b) for (a, b) in B if a in S and b in S]
    if len(districts(S, Bs)) != 1:
        return False
    Ds = [(a, b) for (a, b) in D if a in S and b in S]
    return S <= ancestors(Ds, R)


def is_hedge_ref(D, B, X, Y, small, big):
    """Shpitser and Pearl (2008), Def. 16, with the sets of the paper named F' (small) and F
    (big): for some R, both are R-rooted C-forests, F' is a proper subset of F, F meets X,
    F' does not, and R is a set of ancestors of Y in G_{x-bar}. R is searched over the
    subsets of F'."""
    if not (small < big and big & X and not small & X):
        return False
    Dx = [(a, b) for (a, b) in D if b not in X]
    anY = ancestors(Dx, Y)
    for k in range(1, len(small) + 1):
        for R in itertools.combinations(sorted(small), k):
            R = frozenset(R)
            if R <= anY and is_c_forest(D, B, small, R) and is_c_forest(D, B, big, R):
                return True
    return False


# ============================================ reference: values of formulas


class Model:
    """A random positive model on the DAG with latent roots: latents binary, observed
    vertices with 2 or 3 values, every conditional table positive."""

    def __init__(self, G, rng):
        self.G = G
        N, es, _, lat = G.lean_dag()
        self.N = N
        self.card = [rng.choice([2, 3]) for _ in range(G.n)] + [2] * len(lat)
        self.pa = [sorted(a for (a, b) in es if b == v) for v in range(N)]
        self.cpt = {}
        for v in range(N):
            for pv in itertools.product(*[range(self.card[p]) for p in self.pa[v]]):
                w = [rng.uniform(0.2, 1.0) for _ in range(self.card[v])]
                s = sum(w)
                self.cpt[(v, pv)] = [x / s for x in w]
        self.order = list(range(G.n, N)) + list(range(G.n))
        self._cache = {}
        self._mcache = {}

    def law(self, do=None):
        """The law of the observed vertices under do(X = x) (do: a dict, or None)."""
        key = tuple(sorted((do or {}).items()))
        if key in self._cache:
            return self._cache[key]
        do = do or {}
        out = {}

        def go(i, val, p):
            if i == len(self.order):
                k = tuple(val[v] for v in range(self.G.n))
                out[k] = out.get(k, 0.0) + p
                return
            v = self.order[i]
            if v in do:
                val[v] = do[v]
                go(i + 1, val, p)
                return
            dist = self.cpt[(v, tuple(val[q] for q in self.pa[v]))]
            for x in range(self.card[v]):
                val[v] = x
                go(i + 1, val, p * dist[x])
        go(0, {}, 1.0)
        self._cache[key] = out
        return out

    def marg(self, S, sigma, do=None):
        S = sorted(S)
        key = (tuple(S), tuple(sigma[v] for v in S), tuple(sorted((do or {}).items())))
        if key not in self._mcache:
            self._mcache[key] = sum(p for k, p in self.law(do).items()
                                    if all(k[v] == sigma[v] for v in S))
        return self._mcache[key]


def parse_sx(s):
    toks = re.findall(r'\(|\)|\[[^\]]*\]|[^\s()\[\]]+', s)
    pos = 0

    def ints(t):
        t = t[1:-1].strip()
        return frozenset(int(x) for x in t.split(',')) if t else frozenset()

    def node():
        nonlocal pos
        t = toks[pos]
        pos += 1
        if t == '1':
            return ('one',)
        assert t == '('
        op = toks[pos]
        pos += 1
        if op == 'P':
            r = ('prob', ints(toks[pos]), ints(toks[pos + 1]), ints(toks[pos + 2]))
            pos += 3
        elif op in ('*', '/'):
            a = node()
            b = node()
            r = ('mul' if op == '*' else 'div', a, b)
        elif op == 'S':
            S = ints(toks[pos])
            pos += 1
            r = ('sum', S, node())
        else:
            raise ValueError(op)
        assert toks[pos] == ')'
        pos += 1
        return r
    e = node()
    assert pos == len(toks)
    return e


def expr_vars(e):
    if e[0] == 'prob':
        return e[1] | e[2] | e[3]
    if e[0] == 'one':
        return frozenset()
    if e[0] == 'sum':
        return e[1] | expr_vars(e[2])
    return expr_vars(e[1]) | expr_vars(e[2])


def do_free(e):
    if e[0] == 'prob':
        return not e[3]
    if e[0] == 'one':
        return True
    if e[0] == 'sum':
        return do_free(e[2])
    return do_free(e[1]) and do_free(e[2])


def eval_expr(M, e, sigma):
    """The value of a do-free expression in the observed law of M, at the values sigma:
    prob Y Z = P(Y u Z = sigma) / P(Z = sigma); sum S e sums over the values of S."""
    k = e[0]
    if k == 'one':
        return 1.0
    if k == 'prob':
        return M.marg(e[1] | e[2], sigma) / M.marg(e[2], sigma)
    if k == 'mul':
        return eval_expr(M, e[1], sigma) * eval_expr(M, e[2], sigma)
    if k == 'div':
        return eval_expr(M, e[1], sigma) / eval_expr(M, e[2], sigma)
    S = sorted(e[1])
    tot = 0.0
    for vals in itertools.product(*[range(M.card[v]) for v in S]):
        s2 = dict(sigma)
        s2.update(zip(S, vals))
        tot += eval_expr(M, e[2], s2)
    return tot


# ================================================================ Lean


LEAN_HEAD = r"""import PearlDoCalculus
open PearlDoCalculus PearlDoCalculus.Ctf PearlDoCalculus.ADMG

def mkG (n : ℕ) (es : List (ℕ × ℕ)) (rk : List ℕ) : DAG (Fin n) where
  edge u v := (u.val, v.val) ∈ es ∧ rk.getD u.val 0 < rk.getD v.val 0
  decEdge := fun _ _ => inferInstance
  rank v := rk.getD v.val 0
  rank_strict_mono := fun _ _ h => h.2

def mkA (n : ℕ) (ds bs : List (ℕ × ℕ)) : ADMG (Fin n) where
  dir a b := (a.val, b.val) ∈ ds ∧ a.val < b.val
  decDir := fun _ _ => inferInstance
  bi a b := ((a.val, b.val) ∈ bs ∨ (b.val, a.val) ∈ bs) ∧ a ≠ b
  decBi := fun _ _ => inferInstance
  bi_symm := fun _ _ h => ⟨h.1.symm, h.2.symm⟩
  bi_irrefl := fun _ h => h.2 rfl
  rank v := v.val
  rank_strict_mono := fun _ _ h => h.2

def uset {n : ℕ} [NeZero n] (l : List ℕ) : Finset (Fin n) := (l.map fun u => Fin.ofNat n u).toFinset

def fs {n : ℕ} (S : Finset (Fin n)) : String :=
  "[" ++ String.intercalate "," (((List.finRange n).filter (· ∈ S)).map (toString ·.val)) ++ "]"

def sx {n : ℕ} : DoCalc.Expr (Fin n) → String
  | .prob Y Z X => s!"(P {fs Y} {fs Z} {fs X})"
  | .one => "1"
  | .mul a b => s!"(* {sx a} {sx b})"
  | .div a b => s!"(/ {sx a} {sx b})"
  | .sum S e => s!"(S {fs S} {sx e})"

def sb {n : ℕ} (l : List (ℕ × ℕ)) : SInterv (Fin n) := fun v => (l.find? (·.1 = v.val)).map (·.2)
def ev {n : ℕ} [NeZero n] (v : ℕ) (l : List (ℕ × ℕ)) (x : ℕ) : SAtom (Fin n) := ⟨Fin.ofNat n v, sb l, x⟩

def hedgeStr {n : ℕ} : Option (Finset (Fin n) × Finset (Fin n)) → String
  | none => "none"
  | some (F, F') => s!"{fs F} {fs F'}"

def idStarStr {V : Type} : Option (IdStarOut V) → String
  | none => "none"
  | some .zero => "zero"
  | some (.prod _ _) => "prod"
"""


def lit(S):
    return '(uset ' + str(sorted(S)) + ')'


def lean_graph_def(name, G):
    N, es, rk, _ = G.lean_dag()
    return f'def {name} : DAG (Fin {N}) := mkG {N} {es} {rk}'


def lean_events(evs):
    return '[' + ', '.join(f'ev {v} {[tuple(p) for p in s]} {x}'.replace("'", '')
                           for (v, s, x) in evs) + ']'


class LeanError(Exception):
    pass


def run_lean(root, body, timeout):
    """Runs a Lean file with LEAN_HEAD and the given lines; returns {key: rest} for the
    printed lines 'R key rest'."""
    with tempfile.TemporaryDirectory() as tmp:
        fn = os.path.join(tmp, 'CrossCheck.lean')
        with open(fn, 'w', encoding='utf-8') as fh:
            fh.write(LEAN_HEAD + '\n' + '\n'.join(body) + '\n')
        try:
            r = subprocess.run(['lake', 'env', 'lean', fn], cwd=root, capture_output=True,
                               text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            raise LeanError(f'Lean timed out after {timeout} s')
    res = {}
    for line in r.stdout.splitlines():
        if line.startswith('R '):
            _, key, rest = (line.split(' ', 2) + [''])[:3]
            res[key] = rest.strip()
    if r.returncode != 0:
        raise LeanError((r.stdout[-2000:] + r.stderr[-2000:]).strip())
    return res


def pline(key, expr):
    return f'#eval IO.println ("R {key} " ++ toString ({expr}))'


def sline(key, expr):
    return f'#eval IO.println ("R {key} " ++ ({expr}))'


# ============================================================ procedures


class Result:
    def __init__(self, name):
        self.name = name
        self.cases = 0
        self.fails = []
        self.notes = []
        self.error = None

    def fail(self, msg):
        self.fails.append(msg)

    @property
    def ok(self):
        return self.error is None and not self.fails and self.cases > 0


def disjoint_query(rng, n, wsize=(0, 0)):
    obs = list(range(n))
    Y = subset(rng, obs, 1, 2)
    X = subset(rng, [v for v in obs if v not in Y], 0, 2)
    W = subset(rng, [v for v in obs if v not in Y | X], *wsize)
    return X, Y, W


def proc_dsep(root, rng, count, timeout):
    R = Result('dsep')
    cases, body = [], []
    for i in range(count):
        n = rng.randint(3, 7)
        G = random_graph(rng, n, pdir=0.45, ngroups=0)
        X = subset(rng, range(n), 1, 2)
        Y = subset(rng, [v for v in range(n) if v not in X], 1, 2)
        Z = subset(rng, [v for v in range(n) if v not in X | Y], 0, 3)
        if not Y:
            continue
        cases.append((i, G, X, Y, Z))
        body.append(lean_graph_def(f'g{i}', G))
        body.append(pline(i, f'Computable.dsepSetB g{i} {lit(Z)} {lit(X)} {lit(Y)}'))
    res = run_lean(root, body, timeout)
    for (i, G, X, Y, Z) in cases:
        ref = sep_ref(G.D, [], X, Y, Z)
        R.cases += 1
        if res.get(str(i)) != str(ref).lower():
            R.fail(f'case {i} {G} X={set(X)} Y={set(Y)} Z={set(Z)}: Lean {res.get(str(i))}, '
                   f'reference {ref}')
    return R


def proc_msep(root, rng, count, timeout):
    R = Result('msep')
    cases, body = [], []
    for i in range(count):
        n = rng.randint(3, 6)
        G = random_graph(rng, n)
        X = subset(rng, range(n), 1, 2)
        Y = subset(rng, [v for v in range(n) if v not in X], 1, 2)
        Z = subset(rng, [v for v in range(n) if v not in X | Y], 0, 3)
        if not Y:
            continue
        cases.append((i, G, X, Y, Z))
        body.append(f'#eval IO.println ("R {i} " ++ toString (decide ((mkA {n} {G.D} '
                    f'{G.B}).MSepSet {lit(Z)} {lit(X)} {lit(Y)})))')
    res = run_lean(root, body, timeout)
    for (i, G, X, Y, Z) in cases:
        ref = sep_ref(G.D, G.B, X, Y, Z)
        R.cases += 1
        if res.get(str(i)) != str(ref).lower():
            R.fail(f'case {i} {G} X={set(X)} Y={set(Y)} Z={set(Z)}: Lean {res.get(str(i))}, '
                   f'reference {ref}')
    return R


def proc_idcheck(root, rng, count, timeout):
    R = Result('idCheck')
    cases, body = [], []
    for i in range(count):
        n = rng.randint(2, 6)
        G = random_graph(rng, n)
        X, Y, _ = disjoint_query(rng, n)
        cases.append((i, G, X, Y))
        _, _, _, lat = G.lean_dag()
        body.append(lean_graph_def(f'g{i}', G))
        body.append(pline(i, f'IdAlgo.idCheck g{i} {lit(lat)} {lit(X)} {lit(Y)}'))
    res = run_lean(root, body, timeout)
    yes = 0
    for (i, G, X, Y) in cases:
        ref = id_ref(range(G.n), G.D, G.B, Y, X)
        yes += ref
        R.cases += 1
        if res.get(str(i)) != str(ref).lower():
            R.fail(f'case {i} {G} X={set(X)} Y={set(Y)}: Lean {res.get(str(i))}, '
                   f'reference {ref}')
    R.notes.append(f'{yes} identifiable, {R.cases - yes} not')
    return R


def proc_idcc(root, rng, count, timeout):
    R = Result('idcCheckC')
    cases, body = [], []
    for i in range(count):
        n = rng.randint(3, 6)
        G = random_graph(rng, n)
        X, Y, W = disjoint_query(rng, n, (1, 2))
        if not W:
            continue
        cases.append((i, G, X, Y, W))
        _, _, _, lat = G.lean_dag()
        body.append(lean_graph_def(f'g{i}', G))
        body.append(pline(i, f'Computable.idcCheckC g{i} {lit(lat)} {lit(X)} {lit(Y)} {lit(W)}'))
    res = run_lean(root, body, timeout)
    yes = 0
    for (i, G, X, Y, W) in cases:
        ref = idc_ref(range(G.n), G.D, G.B, Y, X, W)
        yes += ref
        R.cases += 1
        if res.get(str(i)) != str(ref).lower():
            R.fail(f'case {i} {G} X={set(X)} Y={set(Y)} W={set(W)}: Lean '
                   f'{res.get(str(i))}, reference {ref}')
    R.notes.append(f'{yes} identifiable, {R.cases - yes} not')
    return R


def tool_input(G, X, Y, W):
    lines = [f'v{v}' for v in range(G.n)]
    lines += [f'v{a} -> v{b}' for (a, b) in G.D]
    lines += [f'v{a} <-> v{b}' for (a, b) in G.B]
    names = lambda S: ', '.join(f'v{v}' for v in sorted(S))
    lines.append(f'query: {names(Y)} | do({names(X)}), {names(W)}')
    return '\n'.join(lines) + '\n'


def proc_idcn(root, rng, count, timeout):
    """Overlapping queries through `lake exe idcheck`, which normalizes them."""
    R = Result('idcCheckN (tool)')
    t0 = time.time()
    i = 0
    while R.cases < count and i < 200 * count:
        i += 1
        n = rng.randint(3, 5)
        G = random_graph(rng, n)
        obs = list(range(n))
        X = subset(rng, obs, 0, 2)
        W = subset(rng, obs, 1, 2)
        Y = subset(rng, obs, 1, 3)
        Yn, Wn = Y - (X | W), W - X
        if not Yn or not (Y & (X | W) or W & X):
            continue
        # a query P(y | do(X), W) with an empty W is IDC's P(y | do(X)); keep W nonempty
        if not Wn:
            continue
        ref = idc_ref(range(n), G.D, G.B, Yn, X, Wn)
        with tempfile.TemporaryDirectory() as tmp:
            fn = os.path.join(tmp, 'q.txt')
            with open(fn, 'w') as fh:
                fh.write(tool_input(G, X, Y, W))
            try:
                r = subprocess.run(['lake', 'exe', 'idcheck', fn], cwd=root,
                                   capture_output=True, text=True,
                                   timeout=max(60, timeout - (time.time() - t0)))
            except subprocess.TimeoutExpired:
                R.error = 'the tool timed out'
                return R
        out = [ln.strip() for ln in r.stdout.splitlines()]
        ans = next((ln for ln in out if ln in ('yes', 'no')), None)
        norm = any(ln.startswith('normalized:') for ln in out)
        R.cases += 1
        if r.returncode != 0 or ans is None:
            R.fail(f'case {i}: tool exit {r.returncode}: {r.stdout[-300:]} {r.stderr[-300:]}')
        elif (ans == 'yes') != ref or not norm:
            R.fail(f'case {i} {G} X={set(X)} Y={set(Y)} W={set(W)}: tool {ans} '
                   f'(normalized line {norm}), reference {ref}')
    return R


def proc_fixing(root, rng, count, timeout):
    R = Result('idCheckF (fixing)')
    cases, body = [], []
    for i in range(count):
        n = rng.randint(2, 6)
        G = random_graph(rng, n)
        X, Y, _ = disjoint_query(rng, n)
        cases.append((i, G, X, Y))
        body.append(pline(i, f'(mkA {n} {G.D} {G.B}).idCheckF {lit(X)} {lit(Y)}'))
    res = run_lean(root, body, timeout)
    agree_id = 0
    for (i, G, X, Y) in cases:
        ref = id_fix_ref(range(G.n), G.D, G.B, X, Y)
        agree_id += ref == id_ref(range(G.n), G.D, G.B, Y, X)
        R.cases += 1
        if res.get(str(i)) != str(ref).lower():
            R.fail(f'case {i} {G} X={set(X)} Y={set(Y)}: Lean {res.get(str(i))}, '
                   f'reference {ref}')
    R.notes.append(f'the fixing reference agrees with the ID reference on {agree_id} of '
                   f'{R.cases}')
    if agree_id != R.cases:
        R.fail('the two references (fixing, ID) disagree')
    return R


def proc_formula(root, rng, count, timeout):
    R = Result('formula')
    cases, body = [], []
    i = 0
    while len(cases) < count and i < 50 * count:
        i += 1
        n = rng.randint(2, 5)
        G = random_graph(rng, n)
        cond = rng.random() < 0.35
        X, Y, W = disjoint_query(rng, n, (1, 2) if cond else (0, 0))
        if cond and not W:
            continue
        ok = (idc_ref(range(n), G.D, G.B, Y, X, W) if cond
              else id_ref(range(n), G.D, G.B, Y, X))
        if not ok:
            continue
        _, _, _, lat = G.lean_dag()
        body.append(lean_graph_def(f'g{i}', G))
        if cond:
            body.append(sline(f'{i}', f'sx (Formula.idcFormulaS g{i} {lit(lat)} {lit(X)} '
                                      f'{lit(Y)} {lit(W)})'))
            kinds = ['S']
        else:
            body.append(sline(f'{i}', f'sx (Formula.idFormulaS g{i} {lit(lat)} {lit(X)} '
                                      f'{lit(Y)})'))
            body.append(sline(f'{i}r', f'sx (Formula.idFormula g{i} {lit(lat)} {lit(X)} '
                                       f'{lit(Y)})'))
            kinds = ['S', 'r']
        cases.append((i, G, X, Y, W, cond, kinds))
    res = run_lean(root, body, timeout)
    nev = 0
    for (i, G, X, Y, W, cond, kinds) in cases:
        M = Model(G, rng)
        for kind in kinds:
            key = f'{i}' if kind == 'S' else f'{i}r'
            txt = res.get(key)
            R.cases += 1
            if txt is None:
                R.fail(f'case {key}: no output from Lean')
                continue
            e = parse_sx(txt)
            if not do_free(e) or not expr_vars(e) <= set(range(G.n)):
                R.fail(f'case {key}: the formula has a do() or a latent: {txt}')
                continue
            for _ in range(3):
                sigma = {v: rng.randrange(M.card[v]) for v in range(G.n)}
                x = {v: sigma[v] for v in X}
                if cond:
                    truth = M.marg(Y | W, sigma, x) / M.marg(W, sigma, x)
                else:
                    truth = M.marg(Y, sigma, x)
                got = eval_expr(M, e, sigma)
                nev += 1
                if abs(got - truth) > 1e-9 * max(1.0, abs(truth)):
                    R.fail(f'case {key} {G} X={set(X)} Y={set(Y)} W={set(W)} sigma={sigma}: '
                           f'formula {got}, model {truth}; {txt}')
                    break
    R.notes.append(f'{nev} evaluations in random positive models')
    return R


def proc_hedge(root, rng, count, timeout):
    R = Result('hedgeFrom')
    cases, body = [], []
    for i in range(count):
        n = rng.randint(2, 6)
        G = random_graph(rng, n, ngroups=rng.choice([1, 2, 3]))
        X, Y, _ = disjoint_query(rng, n)
        N, _, _, lat = G.lean_dag()
        cases.append((i, G, X, Y))
        body.append(lean_graph_def(f'g{i}', G))
        body.append(sline(i, f'hedgeStr (Hedge.hedgeFrom g{i} {lit(lat)} {lit(X)} {lit(Y)} '
                             f'(List.finRange {N}))'))
    res = run_lean(root, body, timeout)
    found = 0
    for (i, G, X, Y) in cases:
        refid = id_ref(range(G.n), G.D, G.B, Y, X)
        txt = res.get(str(i))
        R.cases += 1
        if txt is None:
            R.fail(f'case {i}: no output from Lean')
            continue
        if txt == 'none':
            if not refid:
                R.fail(f'case {i} {G} X={set(X)} Y={set(Y)}: no hedge, but ID fails')
            continue
        found += 1
        sets = re.findall(r'\[([^\]]*)\]', txt)
        small, big = [frozenset(int(v) for v in s.split(',') if v.strip() != '' and
                                int(v) < G.n) for s in sets]
        if refid:
            R.fail(f'case {i} {G} X={set(X)} Y={set(Y)}: a hedge {txt}, but ID succeeds')
        elif not is_hedge_ref(G.D, G.B, X, Y, small, big):
            R.fail(f'case {i} {G} X={set(X)} Y={set(Y)}: {txt} is not a hedge by the '
                   f'definition (observed parts {set(small)}, {set(big)})')
    R.notes.append(f'{found} hedges checked against the definition, '
                   f'{R.cases - found} queries without one')
    return R


# ---------------------------------------------------------------- counterfactuals


def ctf_setup():
    import phase4_checks as P  # noqa: E402
    from phase4_symbolic import sym_check  # noqa: E402
    return P, sym_check


def ctf_graph(P, rng):
    n = rng.choice([2, 3, 3, 4])
    return P.random_admg(rng, n, pdir=0.5, pbi=0.3)


def ctf_lean_graph(name, G):
    N = G.n + len(G.bi)
    es = [(p, v) for v in range(G.n) for p in G.pa[v]]
    for j, (a, b) in enumerate(G.bi):
        es += [(G.n + j, a), (G.n + j, b)]
    rk = [v + 1 for v in range(G.n)] + [0] * len(G.bi)
    return (f'def {name} : DAG (Fin {N}) := mkG {N} {es} {rk}', list(range(G.n, N)))


def sym(q):
    return [(v, {u: ('c', u, x) for u, x in s}, ('c', v, x)) for (v, s, x) in q]


def proc_ctfcheck(root, rng, count, timeout):
    P, sym_check = ctf_setup()
    R = Result('ctfCheck')
    cases, body = [], []
    for i in range(count):
        G = ctf_graph(P, rng)
        q = [P.random_event(rng, G) for _ in range(rng.randint(1, 3))]
        d, U = ctf_lean_graph(f'g{i}', G)
        body += [d, pline(i, f'ctfCheck g{i} {lit(U)} {lean_events(q)}')]
        cases.append((i, G, q))
    res = run_lean(root, body, timeout)
    binonly = 0
    for (i, G, q) in cases:
        s = sym_check(G, sym(q))
        lean = res.get(str(i))
        R.cases += 1
        if lean != str(s in ('zero', 'ok')).lower():
            R.fail(f'case {i} parents {G.pa} arcs {G.bi} q={q}: Lean {lean}, symbolic {s}')
            continue
        M = P.SCM(G, rng)
        try:
            P.ctfid(G, q, M)
            conc = True
        except P.Fail:
            conc = False
        if lean == 'true' and not conc:
            R.fail(f'case {i} parents {G.pa} arcs {G.bi} q={q}: Lean true, ctfID with binary '
                   f'values fails')
        if lean == 'false' and conc:
            binonly += 1
    nt = sum(1 for (i, _, _) in cases if res.get(str(i)) == 'true')
    R.notes.append(f'Lean: {nt} true, {R.cases - nt} false')
    R.notes.append(f'{binonly} queries identifiable with binary values only (Lean false, '
                   f'binary ctfID passes; expected, phase4_symbolic.py)')
    return R


def proc_idstar(root, rng, count, timeout):
    P, sym_check = ctf_setup()
    R = Result('idStar')
    cases, body = [], []
    for i in range(count):
        G = ctf_graph(P, rng)
        q = [P.random_event(rng, G) for _ in range(rng.randint(1, 3))]
        d, U = ctf_lean_graph(f'g{i}', G)
        body += [d, sline(i, f'idStarStr (idStar g{i} {lit(U)} {lean_events(q)})')]
        cases.append((i, G, q))
    res = run_lean(root, body, timeout)
    binonly = 0
    for (i, G, q) in cases:
        lean = res.get(str(i))
        M = P.SCM(G, rng)
        try:
            val = P.idstar(G, q, M)
            ok = True
        except P.Fail:
            ok = False
        R.cases += 1
        where = f'case {i} parents {G.pa} arcs {G.bi} q={q}'
        if lean is None:
            R.fail(f'{where}: no output from Lean')
        elif lean != 'none' and not ok:
            R.fail(f'{where}: Lean {lean}, ID* (SP08, binary values) fails')
        elif lean == 'zero' and val != 0:
            R.fail(f'{where}: Lean zero, ID* gives {val}')
        elif lean == 'none' and ok:
            if sym_check(G, sym(q)) in ('zero', 'ok'):
                R.fail(f'{where}: Lean none, ID* and the symbolic check succeed')
            else:
                binonly += 1
    kinds = [res.get(str(i)) for (i, _, _) in cases]
    R.notes.append('Lean: ' + ', '.join(f'{k} {kinds.count(k)}'
                                        for k in ('zero', 'prod', 'none')))
    R.notes.append(f'{binonly} queries identifiable with binary values only (expected)')
    return R


def proc_idcstar(root, rng, count, timeout):
    P, _ = ctf_setup()
    import phase4_idc_reference as RF  # noqa: E402
    R = Result('idcStar')
    cases, body = [], []
    for i in range(count):
        G = ctf_graph(P, rng)
        g = [P.random_event(rng, G) for _ in range(rng.randint(1, 2))]
        dl = [P.random_event(rng, G) for _ in range(rng.randint(1, 2))]
        d, U = ctf_lean_graph(f'g{i}', G)
        body += [d, pline(i, f'idcStar g{i} {lit(U)} {lean_events(g)} {lean_events(dl)}')]
        cases.append((i, G, g, dl))
    res = run_lean(root, body, timeout)
    yes = wit = 0
    wrng = random.Random(rng.randrange(1 << 30))
    for (i, G, g, dl) in cases:
        lean = res.get(str(i))
        R.cases += 1
        if lean is None:
            R.fail(f'case {i}: no output from Lean')
            continue
        if lean == 'true':
            yes += 1
            if RF.witness(G, g, dl, wrng):
                wit += 1
                R.fail(f'case {i} parents {G.pa} arcs {G.bi} gamma={g} delta={dl}: IDC* '
                       f'says yes, but two models with the same P* give different values')
    R.notes.append(f'{yes} queries with the answer yes, each searched for a witness '
                   f'of non-identifiability (soundness only)')
    return R


def proc_selftest(root, rng, count, timeout):
    """The references on textbook facts, and two negative controls: a comparison that must
    fail does fail. No Lean."""
    R = Result('self-test')

    def expect(name, got, want):
        R.cases += 1
        if got != want:
            R.fail(f'{name}: got {got}, expected {want}')
    # d-separation: chain, fork, collider, and a collider opened by a descendant
    expect('chain 0->1->2, 0 _||_ 2 | 1', sep_ref([(0, 1), (1, 2)], [], {0}, {2}, {1}), True)
    expect('chain, 0 _||_ 2', sep_ref([(0, 1), (1, 2)], [], {0}, {2}, set()), False)
    expect('collider 0->2<-1, 0 _||_ 1', sep_ref([(0, 2), (1, 2)], [], {0}, {1}, set()), True)
    expect('collider, given its child 3', sep_ref([(0, 2), (1, 2), (2, 3)], [], {0}, {1}, {3}),
           False)
    expect('arc 0<->1, m-connected', sep_ref([], [(0, 1)], {0}, {1}, set()), False)
    # identification: the bow and the front door (Pearl 2009, Sec. 3.3-3.4)
    expect('bow x->y, x<->y', id_ref({0, 1}, [(0, 1)], [(0, 1)], {1}, {0}), False)
    expect('front door', id_ref({0, 1, 2}, [(0, 1), (1, 2)], [(0, 2)], {2}, {0}), True)
    expect('back door z->x, z->y, x->y',
           id_ref({0, 1, 2}, [(0, 1), (0, 2), (1, 2)], [], {2}, {1}), True)
    expect('fixing agrees on the bow', id_fix_ref({0, 1}, [(0, 1)], [(0, 1)], {0}, {1}), False)
    expect('fixing, front door', id_fix_ref({0, 1, 2}, [(0, 1), (1, 2)], [(0, 2)], {0}, {2}),
           True)
    expect('bow hedge', is_hedge_ref([(0, 1)], [(0, 1)], {0}, {1}, frozenset({1}),
                                     frozenset({0, 1})), True)
    hg = Graph(6, [(0, 3), (1, 4), (2, 5), (3, 4), (4, 5)], [[0, 1, 2], [0, 2, 4], [0, 3]])
    expect('a hedge whose root 0 has a child in F (roots {0, 4})',
           is_hedge_ref(hg.D, hg.B, {1, 3}, {0, 4}, frozenset({0, 4}), frozenset({0, 1, 3, 4})),
           True)
    expect('reversed pair is not a hedge', is_hedge_ref([(0, 1)], [(0, 1)], {0}, {1},
                                                        frozenset({0, 1}), frozenset({1})), False)
    expect('a set without arcs is not a C-forest', is_c_forest([(0, 1)], [], frozenset({0, 1}),
                                                              frozenset({1})), False)
    # IDC: P(y | do(x), z) on x -> z -> y moves z into the intervention
    expect('IDC chain', idc_ref({0, 1, 2}, [(0, 1), (1, 2)], [], {2}, {0}, {1}), True)
    # formulas: the front-door formula is right; the bow's P(y | x) is not P(y | do(x))
    fd = Graph(3, [(0, 1), (1, 2)], [[0, 2]])
    e = parse_sx('(S [1] (* (P [1] [0] []) (S [0] (* (P [2] [0,1] []) (P [0] [] [])))))')
    bow = Graph(2, [(0, 1)], [[0, 1]])
    bad = parse_sx('(P [1] [0] [])')
    for _ in range(3):
        M = Model(fd, rng)
        sg = {v: rng.randrange(M.card[v]) for v in range(3)}
        R.cases += 1
        if abs(eval_expr(M, e, sg) - M.marg({2}, sg, {0: sg[0]})) > 1e-9:
            R.fail('the front-door formula does not evaluate to the effect')
    Mb = Model(bow, rng)
    worst = max(abs(eval_expr(Mb, bad, {0: a, 1: b}) - Mb.marg({1}, {0: a, 1: b}, {0: a}))
                for a in range(Mb.card[0]) for b in range(Mb.card[1]))
    R.cases += 1
    if worst < 1e-6:
        R.fail('negative control: P(y | x) equals P(y | do(x)) on the bow')
    R.notes.append('textbook facts and negative controls')
    return R


PROCS = [
    ('self-test', proc_selftest, 'textbook facts on the references; negative controls',
     'n/a', 1, 60),
    ('dsep', proc_dsep, 'Pearl (2009) Def. 1.2.3, simple paths', 'independent', 12, 300),
    ('msep', proc_msep, 'Richardson (2003) Sec. 2.1, simple paths', 'independent', 12, 300),
    ('idCheck', proc_idcheck, 'ID, Shpitser & Pearl (2008) Fig. 4', 'independent', 12, 300),
    ('idcCheckC', proc_idcc, 'IDC, Shpitser & Pearl (2006) Fig. 3', 'independent', 10, 300),
    ('idcCheckN', proc_idcn, 'IDC after normalizing the query, through `lake exe idcheck`',
     'independent (the normalization is the meaning of the query)', 3, 120),
    ('idCheckF', proc_fixing, 'fixing, Richardson et al. (2023) one-line ID',
     'independent', 10, 300),
    ('formula', proc_formula, 'value in random positive models vs. do() in the model',
     'independent (semantic)', 6, 300),
    ('hedge', proc_hedge, 'hedge, Shpitser & Pearl (2008) Defs 15-16; exists iff ID fails',
     'independent', 10, 300),
    ('ctfCheck', proc_ctfcheck, 'symbolic prototype (phase4_symbolic.py); ctfID with binary '
     'values (Correa et al. 2021)', 'prototype: same design, not translated; ctfID: '
     'independent', 4, 600),
    ('idStar', proc_idstar, 'ID*, SP08 Fig. 12 with minimized subscripts, binary values',
     'independent', 4, 600),
    ('idcStar', proc_idcstar, 'soundness: witness search for two models with the same P*',
     'independent (semantic), one direction only', 3, 900),
]

CI_COUNTS = {'self-test': 1, 'dsep': 300, 'msep': 300, 'idCheck': 300, 'idcCheckC': 200,
             'idcCheckN': 25, 'idCheckF': 200, 'formula': 60, 'hedge': 200, 'ctfCheck': 80,
             'idStar': 80, 'idcStar': 50}
CI_TIMEOUTS = {'idcCheckN': 900, 'ctfCheck': 3600, 'idStar': 3600, 'idcStar': 3600}


def main():
    args = sys.argv[1:]
    root = os.path.abspath(args[0])
    scale, only, summary, tmo = 'small', None, None, None
    i = 1
    while i < len(args):
        if args[i] == '--scale':
            scale = args[i + 1]
            i += 2
        elif args[i] == '--only':
            only = set(args[i + 1].split(','))
            i += 2
        elif args[i] == '--summary':
            summary = args[i + 1]
            i += 2
        elif args[i] == '--timeout':
            tmo = int(args[i + 1])
            i += 2
        else:
            sys.exit(f'unknown argument {args[i]}')
    results = []
    for k, (name, fn, ref, indep, small, stime) in enumerate(PROCS):
        if only and name not in only:
            continue
        count = CI_COUNTS[name] if scale == 'ci' else small
        timeout = tmo or (CI_TIMEOUTS.get(name, 1200) if scale == 'ci' else stime)
        rng = random.Random(20261205 + k)
        t0 = time.time()
        try:
            res = fn(root, rng, count, timeout)
        except LeanError as e:
            res = Result(name)
            res.error = str(e)
        res.name = name
        res.ref, res.indep, res.secs = ref, indep, time.time() - t0
        results.append(res)
        status = 'PASS' if res.ok else 'FAIL'
        print(f'{name}: {res.cases} cases compared, {status} ({res.secs:.0f} s)')
        for n in res.notes:
            print(f'    {n}')
        if res.error:
            print(f'    error: {res.error[:1500]}')
        for f in res.fails[:10]:
            print(f'    {f}')
        sys.stdout.flush()
    allok = all(r.ok for r in results)
    print('CROSS-CHECK PASSED' if allok else 'CROSS-CHECK FAILED')
    if summary:
        with open(summary, 'a', encoding='utf-8') as fh:
            fh.write('## Cross-check of the computable procedures\n\n')
            fh.write(f'Scale `{scale}`. **{"PASS" if allok else "FAIL"}**\n\n')
            fh.write('| procedure | cases | reference | independent? | result |\n')
            fh.write('|---|---|---|---|---|\n')
            for r in results:
                fh.write(f'| `{r.name}` | {r.cases} | {r.ref} | {r.indep} | '
                         f'{"PASS" if r.ok else "FAIL"} |\n')
            fh.write('\n')
            for r in results:
                lines = [f'{r.name}: {r.cases} cases compared, '
                         f'{"PASS" if r.ok else "FAIL"} ({r.secs:.0f} s)']
                lines += [f'  {n}' for n in r.notes]
                if r.error:
                    lines.append(f'  error: {r.error[:1500]}')
                lines += [f'  {f}' for f in r.fails[:10]]
                fh.write('```\n' + '\n'.join(lines) + '\n```\n')
    return 0 if allok else 1


if __name__ == '__main__':
    sys.exit(main())
