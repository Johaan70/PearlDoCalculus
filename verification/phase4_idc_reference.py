r"""Phase 4, D9 (docs/design-phase4.md, Progress v4.360): a reference for the identifiability of
conditional counterfactuals P(gamma | delta) from P*, by CLB21 Lemma 3, against IDC*.

Usage: python3 -I verification/phase4_idc_reference.py verification
       python3 -I verification/phase4_idc_reference.py verification lean K [seconds]
       python3 -I verification/phase4_idc_reference.py verification full K [seconds]
  The queries are exactly D8's (seed 20261204, 300 graphs). The first form runs the
  analysis, in about a minute. Lean is slow in #eval (below), so its results are kept in
  phase4_idc_reference_lean.txt, filled by the other two forms, K queries at a time
  ('lean': lines 3 and 4; 'full': the whole idcStar, on queries with at most 5 vertices),
  one query at a time, each with a time limit (default 240 s; over it: TIMEOUT).

Parts:
  (a) The Lean idcStar (Ctf/Idc.lean) against D8's Python reading of it
      (phase4_twin_check.py). Lean's check (ctfCheck) takes exponential time in #eval: its
      key equality recurses with fuel |V| without memoization, about 80 s for one query
      on six vertices. So on every query Lean runs lines 3 and 4 with its own definitions
      (zeroQ, test4, step4, as idcStarN does), and prints the pair that line 5 gets; it is
      compared with D8's pair, and line 5 (the check for gamma and delta, and for delta) is
      then applied by phase4_checks.ctfid. The full idcStar is run on a few small queries
      and compared with that decision. Lean's #eval is slow everywhere, not only in the
      check: subscripts are closures, and `minimize` recomputes ancestor sets each time one
      is applied, so `vars` alone takes 8-20 s. Lean therefore runs on a sample: every
      query where D8's two readings, or D8's and Lean's line 5, differ, and every 50th
      other query, all on at most 6 Lean vertices. D8's own line 5 differs from Lean's: its
      denominator is a sum over the values of gamma ('line5_d8!=lean').
      Python decides identifiability with binary values; Lean, for every set of values.
      They can differ: a query can be 0 in every binary model (a case split over a summed
      binary variable) and still not be identifiable once that variable has a third value.
      'lean_full!=trace+line5' counts this. So the Python counts below are for binary
      values; the named examples E1-E3 are argued for every set of values in the note.
  (b) References by CLB21 Lemma 3: the conditional is identifiable iff the ctf-factor over
      D* is, as a function of d* \ x*: for every value of its summed variables and of Y*
      (decided by phase4_checks.ctfid, the check proved sound and complete in Lean, M8).
      * 'lit':  Def. 7 as printed: ancestral sets merge when they share a counterfactual
                variable or a bidirected edge joins them; Algorithm 1's normalization only
                (minimization, repeated and contradictory events).
      * 'litv': as 'lit', and sets also merge when they share a vertex.
      * 'mrg':  as 'litv', after the merges of make-cg on gamma and delta: events of gamma
                in a node with an event of delta are dropped (they are implied).
      * 'mrgg': as 'mrg', but the factor need only be identifiable at the given values
                y* (for every value of the summed variables): the other reading of
                "P(D* = d*) is identifiable".
      A verdict 'ID' of 'lit', 'litv' or 'mrg' implies identifiability: Eq. (25) writes the
      conditional as a ratio of sums of identifiable terms (if Eq. (25) holds; it is checked
      numerically). A verdict 'NONID' is Lemma 3's "only if" half.
      Eq. (25) itself (the ratio of sums over D*) is computed in the model and compared
      with the true conditional, for each reading.
  (c) Witnesses of non-identifiability: three couplings of one model's response functions
      ('orig', 'indep', 'como'), which share all kernels and so agree on P*; the observed
      law is checked positive, and delta possible in each. Different conditionals are a
      witness. Not finding one proves nothing.
  (d) Algorithms against the references and the witnesses:
      * 'm':   IDC* line 4 on the merged counterfactual graph (D6's reading);
      * 't':   IDC* as in Lean (twin graph, line 5 as in Lean), proved sound in Lean;
      * 'a':   't' amended: before line 4, at every step, drop the events of gamma that are
               in a make-cg node with an event of delta.
"""
import sys, os, random, itertools, subprocess, tempfile
sys.path.insert(0, sys.argv[1])
import phase4_checks as P
from fractions import Fraction as F

ROOT = os.path.dirname(os.path.abspath(sys.argv[1]))

# ---------------------------------------------------------------- IDC*, twin reading (D8)


def norm(G, events):
    out = []
    for (v, s, x) in events:
        sd = dict(s)
        if v in sd:
            if sd[v] != x:
                return None
            continue
        out.append((v, P.minimize(G, v, s), x))
    return out


def copy_graph(G, events):
    nodes, par = set(), {}
    stack = [(v, s) for (v, s, _) in events]
    while stack:
        c = stack.pop()
        if c in nodes:
            continue
        nodes.add(c)
        v, s = c
        sd = dict(s)
        ps = []
        for p in G.pa[v]:
            if p in sd:
                continue
            pc = (p, P.minimize(G, p, s))
            ps.append(pc)
            stack.append(pc)
        par[c] = ps
    edges = [(p, c) for c in nodes for p in par[c]]
    allnodes = list(nodes)
    for v in range(G.n):
        cs = [c for c in nodes if c[0] == v]
        if len(cs) > 1:
            allnodes.append(('eps', v))
            edges += [(('eps', v), c) for c in cs]
    for (a, b) in G.bi:
        cs = [c for c in nodes if c[0] in (a, b)]
        if len(cs) > 1:
            allnodes.append(('U', a, b))
            edges += [(('U', a, b), c) for c in cs]
    return nodes, par, allnodes, edges


def desc(nodes, par, c):
    out, stack = set(), [c]
    while stack:
        w = stack.pop()
        for r in nodes:
            if r not in out and w in par[r]:
                out.add(r)
                stack.append(r)
    return out


def idc_twin(G, gamma, delta, M, line5='lean', amend=False):
    """Value of P(gamma | delta), or raises P.Fail. line5: 'd8' (D8's denominator, a sum
    over the values of gamma) or 'lean' (the check for delta)."""
    g = norm(G, gamma)
    if g is None:
        return F(0)
    d = norm(G, delta)
    cg = P.make_cg(G, g + d)
    if cg is None:
        return F(0)
    if amend:
        dcls = set(cg.find((v, s)) for (v, s, _) in d)
        g = [e for e in g if cg.find((e[0], e[1])) not in dcls]
        if not g:
            return F(1)
    nodes, par, alln, edges = copy_graph(G, g + d)
    gcls = set((v, s) for (v, s, _) in g)
    for (v, s, x) in d:
        c = (v, s)
        if c in gcls:
            continue
        e2 = [(a, b) for (a, b) in edges if a != c]
        C = set((u, t) for (u, t, _) in d) - {c}
        if P.dsep(alln, e2, {c}, gcls, C):
            de = desc(nodes, par, c)
            ng = [(u, P.S({**dict(t), v: x}) if (u, t) in de else t, y) for (u, t, y) in g]
            nd = [(u, P.S({**dict(t), v: x}) if (u, t) in de else t, y)
                  for (u, t, y) in d if (u, t) != c]
            return idc_twin(G, ng, nd, M, line5, amend)
    num = P.ctfid(G, g + d, M)
    if line5 == 'lean':
        den = P.ctfid(G, d, M)
    else:
        den = F(0)
        for ys in itertools.product((0, 1), repeat=len(g)):
            g2 = [(v, s, y) for (v, s, _), y in zip(g, ys)]
            den += P.ctfid(G, g2 + d, M)
    if den == 0:
        return 'UNDEFINED'
    return num / den


def run(f, *a, **k):
    try:
        return f(*a, **k)
    except P.Fail:
        return 'FAIL'

# ---------------------------------------------------------------- CLB21 Lemma 3


def lemma3(G, gamma, delta, M, reading):
    """('ZERO' | 'ONE' | 'ID' | 'NONID', eq25 value or None)."""
    g = norm(G, gamma)
    if g is None:
        return 'ZERO', None
    d = norm(G, delta)
    xv = {}
    for (v, s, x) in d:
        assert xv.get((v, s), x) == x, 'delta impossible'
        xv[(v, s)] = x
    if reading in ('mrg', 'mrgg'):
        cg = P.make_cg(G, g + d)
        if cg is None:
            return 'ZERO', None
        dcls = set(cg.find((v, s)) for (v, s, _) in d)
        g = [e for e in g if cg.find((e[0], e[1])) not in dcls]
    yv = {}
    for (v, s, y) in g:
        c = (v, s)
        if c in xv:
            if xv[c] != y:
                return 'ZERO', None
            continue
        if yv.get(c, y) != y:
            return 'ZERO', None
        yv[c] = y
    if not yv:
        return 'ONE', None
    W = list(yv) + [c for c in xv if c not in yv]
    sets = []
    for (w, t) in W:
        X = set(dict(t))
        an = P.anc_cut_out(G, w, X)
        Xc = set(u for u in an if u != w and (u, P.minimize(G, u, t)) in xv)
        sets.append(set((u, P.minimize(G, u, t)) for u in P.anc_cut_out(G, w, X | Xc)))
    par = list(range(len(W)))

    def find(i):
        while par[i] != i:
            i = par[i]
        return i
    for i, j in itertools.combinations(range(len(W)), 2):
        Vi, Vj = set(u for u, _ in sets[i]), set(u for u, _ in sets[j])
        join = bool(sets[i] & sets[j]) or any(
            (a in Vi and b in Vj) or (a in Vj and b in Vi) for (a, b) in G.bi)
        if reading in ('litv', 'mrg', 'mrgg') and Vi & Vj:
            join = True
        if join:
            par[find(j)] = find(i)
    yroots = set(find(i) for i, c in enumerate(W) if c in yv)
    D = set()
    for i in range(len(W)):
        if find(i) in yroots:
            D |= sets[i]
    D = sorted(D)
    known = {**xv, **yv}
    free = [c for c in D if c not in known]
    ys = [c for c in D if c in yv]

    def events(fv, yvals):
        vals = {**xv, **dict(zip(ys, yvals)), **dict(zip(free, fv))}
        out = []
        for (w, t) in D:
            td = dict(t)
            pa = {}
            for p in G.pa[w]:
                if p in td:
                    pa[p] = td[p]
                else:
                    pa[p] = vals[(p, P.minimize(G, p, t))]
            out.append((w, P.S(pa), vals[(w, t)]))
        return out
    status = 'ID'
    # the factor must be identifiable as a function of d* \ x*: every value of the summed
    # variables, and of Y* (the denominator of Eq. (25) sums over y*)
    for fv in itertools.product((0, 1), repeat=len(free)):
        yrange = [tuple(yv[c] for c in ys)] if reading == 'mrgg' else \
            itertools.product((0, 1), repeat=len(ys))
        for yy in yrange:
            try:
                P.ctfid(G, events(fv, yy), M)
            except P.Fail:
                status = 'NONID'
                break
        if status == 'NONID':
            break
    eq = None
    if len(free) + len(ys) <= 7:
        num = sum((M.prob(events(fv, [yv[c] for c in ys]))
                   for fv in itertools.product((0, 1), repeat=len(free))), F(0))
        den = sum((M.prob(events(fv, yy)) for fv in itertools.product((0, 1), repeat=len(free))
                   for yy in itertools.product((0, 1), repeat=len(ys))), F(0))
        eq = num / den if den else 'UNDEFINED'
    return status, eq

# ---------------------------------------------------------------- witnesses


def positive(M):
    n = M.G.n
    return all(M.prob([(v, (), x) for v, x in enumerate(a)]) > 0
               for a in itertools.product((0, 1), repeat=n))


def witness(G, gamma, delta, wrng, tries=4):
    for _ in range(tries):
        M = P.SCM(G, wrng)
        if not positive(M):
            continue
        vals = []
        for c in ('orig', 'indep', 'como'):
            pd = P.prob_coupling(M, delta, c)
            if pd == 0:
                break
            vals.append(P.prob_coupling(M, gamma + delta, c) / pd)
        if len(vals) == 3 and len(set(vals)) > 1:
            return True
    return False

# ---------------------------------------------------------------- Lean


LEAN_HEAD = """import PearlDoCalculus.Ctf.Idc
open PearlDoCalculus PearlDoCalculus.Ctf
def mkG (n : ℕ) (es : List (ℕ × ℕ)) (rk : List ℕ) : DAG (Fin n) where
  edge u v := (u.val, v.val) ∈ es ∧ rk.getD u.val 0 < rk.getD v.val 0
  decEdge := fun _ _ => inferInstance
  rank v := rk.getD v.val 0
  rank_strict_mono := fun _ _ h => h.2
def sb {n : ℕ} (l : List (ℕ × ℕ)) : SInterv (Fin n) := fun v => (l.find? (·.1 = v.val)).map (·.2)
def ev {n : ℕ} [NeZero n] (v : ℕ) (l : List (ℕ × ℕ)) (x : ℕ) : SAtom (Fin n) := ⟨Fin.ofNat n v, sb l, x⟩
def uset {n : ℕ} [NeZero n] (l : List ℕ) : Finset (Fin n) := (l.map fun u => Fin.ofNat n u).toFinset
def showA {n : ℕ} (a : SAtom (Fin n)) : String :=
  let sub := String.intercalate "/" ((List.finRange n).filterMap fun v => (a.sub v).map fun c => s!"{v.val}:{c}")
  s!"{a.v.val},{sub},{a.val}"
def showQ {n : ℕ} (q : SQuery (Fin n)) : String := String.intercalate ";" (q.map showA)
/-- Lines 3 and 4 of `idcStarN`, with its definitions, and the pair that line 5 gets. -/
def trace4 {n : ℕ} (G : DAG (Fin n)) (U : Finset (Fin n)) : ℕ → SQuery (Fin n) → SQuery (Fin n) → String
  | 0, γ, δ => s!"F|{showQ γ}|{showQ δ}"
  | k + 1, γ, δ =>
    if zeroQ G U (γ ++ δ) then "Z" else
      match δ.find? (test4 G U γ δ) with
      | some e => trace4 G U k (step4 G γ δ e).1 (step4 G γ δ e).2
      | none => s!"F|{showQ γ}|{showQ δ}"
"""


def lean_events(evs):
    return '[' + ', '.join(f'ev {v} {list(s)} {x}'.replace('(', '(').replace("'", '')
                           for (v, s, x) in evs) + ']'


def lean_run(cases, full=False, limit=3000):
    """cases: list of (G, [(gamma, delta)]). Returns {(i, j): output}: the trace of lines 3
    and 4 ('Z', or 'F|gamma|delta'), or with full=True the value of idcStar."""
    out = [LEAN_HEAD]
    for i, (G, qs) in enumerate(cases):
        if not qs:
            continue
        N = G.n + len(G.bi)
        es = [(p, v) for v in range(G.n) for p in G.pa[v]]
        for j, (a, b) in enumerate(G.bi):
            es += [(G.n + j, a), (G.n + j, b)]
        rk = [v + 1 for v in range(G.n)] + [0] * len(G.bi)
        U = list(range(G.n, N))
        out.append(f'def g{i} : DAG (Fin {N}) := mkG {N} {es} {rk}')
        for j, (g, d) in enumerate(qs):
            if full:
                out.append(f'#eval IO.println s!"R {i} {j} {{idcStar g{i} (uset {U}) '
                           f'{lean_events(g)} {lean_events(d)}}}"')
            else:
                out.append(f'#eval IO.println s!"R {i} {j} {{trace4 g{i} (uset {U}) '
                           f'{len(d)} {lean_events(g)} {lean_events(d)}}}"')
    with tempfile.TemporaryDirectory() as tmp:
        fn = os.path.join(tmp, 'D9.lean')
        with open(fn, 'w') as fh:
            fh.write('\n'.join(out) + '\n')
        r = subprocess.run(['lake', 'env', 'lean', fn], cwd=ROOT, capture_output=True,
                           text=True, timeout=limit)
    res = {}
    for line in r.stdout.splitlines():
        if line.startswith('R '):
            _, i, j, rest = line.split(' ', 3)
            res[(int(i), int(j))] = rest.strip()
    if r.returncode != 0 or not res:
        print('LEAN ERROR', r.stdout[-3000:], r.stderr[-3000:])
        sys.exit(1)
    return res

def parse_q(txt):
    out = []
    for a in filter(None, txt.split(';')):
        v, sub, x = a.split(',')
        sd = {}
        for kv in filter(None, sub.split('/')):
            k, c = kv.split(':')
            sd[int(k)] = int(c)
        out.append((int(v), P.S(sd), int(x)))
    return out


def twin_trace(G, gamma, delta):
    """D8's lines 3 and 4 (idc_twin), returning 'Z' or the normalized pair for line 5."""
    g = norm(G, gamma)
    if g is None:
        return 'Z'
    d = norm(G, delta)
    if P.make_cg(G, g + d) is None:
        return 'Z'
    nodes, par, alln, edges = copy_graph(G, g + d)
    gcls = set((v, s) for (v, s, _) in g)
    for (v, s, x) in d:
        c = (v, s)
        if c in gcls:
            continue
        e2 = [(a, b) for (a, b) in edges if a != c]
        C = set((u, t) for (u, t, _) in d) - {c}
        if P.dsep(alln, e2, {c}, gcls, C):
            de = desc(nodes, par, c)
            ng = [(u, P.S({**dict(t), v: x}) if (u, t) in de else t, y) for (u, t, y) in g]
            nd = [(u, P.S({**dict(t), v: x}) if (u, t) in de else t, y)
                  for (u, t, y) in d if (u, t) != c]
            return twin_trace(G, ng, nd)
    return (sorted(set(g)), sorted(set(d)))


def lean_decision(G, tr, M):
    """Line 5 in Python (ctfid for gamma and delta, and for delta) on Lean's trace."""
    if tr == 'Z':
        return True
    _, gs, ds = tr.split('|')
    g, d = parse_q(gs), parse_q(ds)
    try:
        P.ctfid(G, g + d, M)
        P.ctfid(G, d, M)
        return True
    except P.Fail:
        return False


def lean_final(G, tr):
    if tr == 'Z':
        return 'Z'
    _, gs, ds = tr.split('|')
    g, d = norm(G, parse_q(gs)), norm(G, parse_q(ds))
    if g is None or P.make_cg(G, g + d) is None:
        return 'Z'
    return (sorted(set(g)), sorted(set(d)))

# ---------------------------------------------------------------- main


CACHE = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'phase4_idc_reference_lean.txt')
SEED, GRAPHS = 20261204, 300
LMAX = 6  # Lean vertices (observed and latent) of the queries run in Lean


def queries():
    rng = random.Random(SEED)
    rows = []
    for it in range(GRAPHS):
        n = rng.randint(3, 4)
        G = P.random_admg(rng, n)
        M = P.SCM(G, rng)
        j = 0
        for _ in range(5):
            gamma = sorted(set(P.random_event(rng, G) for _ in range(rng.randint(1, 2))))
            delta = sorted(set(P.random_event(rng, G) for _ in range(rng.randint(1, 3))))
            pd = M.prob(delta)
            if pd == 0:
                continue
            rows.append(dict(i=it, j=j, G=G, M=M, g=gamma, d=delta,
                             truth=M.prob(gamma + delta) / pd))
            j += 1
    return rows


def sample(rows):
    """The queries run in Lean, all on at most LMAX Lean vertices: those where D8's two
    readings or the two line 5 differ, then every 50th other query."""
    out = []
    for r in rows:
        G, M, g, d = r['G'], r['M'], r['g'], r['d']
        mm = run(P.idcstar, G, g, d, M, True, True) != 'FAIL'
        tl = run(idc_twin, G, g, d, M, 'lean') != 'FAIL'
        t8 = run(idc_twin, G, g, d, M, 'd8') != 'FAIL'
        if (mm != tl or t8 != tl) and r['G'].n + len(r['G'].bi) <= LMAX:
            out.append(r)
    small = [r for r in rows if r not in out and r['G'].n + len(r['G'].bi) <= LMAX]
    return out + small[::50]


def load_cache():
    tr, full = {}, {}
    if os.path.exists(CACHE):
        for line in open(CACHE):
            kind, i, j, rest = line.rstrip('\n').split(' ', 3)
            (tr if kind == 'T' else full)[(int(i), int(j))] = rest
    return tr, full


def lean_chunk(rows, k, full, limit):
    """Evaluate the next k sampled queries in Lean, one at a time, and append them to the
    cache; a query that takes more than `limit` seconds is recorded as TIMEOUT."""
    tr, fl = load_cache()
    done = fl if full else tr
    todo = [r for r in sample(rows) if (r['i'], r['j']) not in done]
    if full:
        todo = [r for r in todo if r['G'].n + len(r['G'].bi) <= 5]
    todo = todo[:k]
    if not todo:
        print('nothing to do')
        return
    for r in todo:
        try:
            out = lean_run([(r['G'], [(r['g'], r['d'])])], full=full, limit=limit)[(0, 0)]
        except subprocess.TimeoutExpired:
            out = 'TIMEOUT'
        with open(CACHE, 'a') as fh:
            fh.write(f"{'F' if full else 'T'} {r['i']} {r['j']} {out}\n")
        print(r['i'], r['j'], out[:60], flush=True)


def named():
    """Small queries, by hand in docs/design-phase4.md (Progress v4.360)."""
    cases = [
        ('E1: X -> Y, X <-> Y; P(X=0 | Y_{x=0}=0)', P.ADMG(2, [[], [0]], [(0, 1)]),
         [(0, (), 0)], [(1, P.S({0: 0}), 0)]),
        ('E2: D8 m_only; 0->1->2, 0<->1, 1<->2', P.ADMG(3, [[], [0], [1]], [(0, 1), (1, 2)]),
         [(1, P.S({2: 1}), 1), (2, (), 0)],
         [(1, (), 1), (2, P.S({0: 1}), 1), (2, P.S({1: 1}), 0)]),
        ('E3: 1->2, 1->3, 2->3, 0<->1, 1<->3; P(V1=0 | V2=0, V3=1, V3_{v1=0,v2=0}=1)',
         P.ADMG(4, [[], [], [1], [1, 2]], [(0, 1), (1, 3)]),
         [(1, (), 0)], [(2, (), 0), (3, (), 1), (3, P.S({1: 0, 2: 0}), 1)]),
    ]
    rng = random.Random(SEED + 2)
    for name, G, g, d in cases:
        M = P.SCM(G, rng)
        while M.prob(d) == 0 or not positive(M):
            M = P.SCM(G, rng)
        refs = {k: lemma3(G, g, d, M, k)[0] for k in ('litv', 'mrg', 'mrgg')}
        algs = {k: str(run(f)) for k, f in (
            ('m', lambda: P.idcstar(G, g, d, M, True, True)),
            ('t', lambda: idc_twin(G, g, d, M, 'lean')),
            ('a', lambda: idc_twin(G, g, d, M, 'lean', True)))}
        print(name, refs, algs, 'truth', M.prob(g + d) / M.prob(d),
              'witness', witness(G, g, d, random.Random(SEED + 3), tries=8))


def main():
    rows = queries()
    if len(sys.argv) > 2:
        lean_chunk(rows, int(sys.argv[3]), sys.argv[2] == 'full',
                   int(sys.argv[4]) if len(sys.argv) > 4 else 240)
        return
    wrng = random.Random(SEED + 1)
    trc, fullc = load_cache()
    st = {}

    def inc(k):
        st[k] = st.get(k, 0) + 1
    ex = {}

    def note(k, r, extra=None):
        if len(ex.setdefault(k, [])) < 3:
            ex[k].append((r['G'].pa, r['G'].bi, r['g'], r['d'], extra))
    st['lean_sample_size'] = len(sample(rows))
    for r in rows:
        G, M, g, d, truth = r['G'], r['M'], r['g'], r['d'], r['truth']
        inc('queries')
        t8 = run(idc_twin, G, g, d, M, 'd8')
        tl = run(idc_twin, G, g, d, M, 'lean')
        am = run(idc_twin, G, g, d, M, 'lean', True)
        mm = run(P.idcstar, G, g, d, M, True, True)
        # (a)
        if (t8 != 'FAIL') != (tl != 'FAIL'):
            inc('line5_d8!=lean')
            note('line5_d8!=lean', r, (t8, tl))
        key = (r['i'], r['j'])
        if key in trc and trc[key] == 'TIMEOUT':
            inc('lean_timeout')
        elif key in trc:
            inc('lean_traced')
            ok = lean_final(G, trc[key]) == twin_trace(G, g, d)
            inc('lean_trace=python' if ok else 'lean_trace!=python')
            if not ok:
                note('lean_trace!=python', r, (trc[key], twin_trace(G, g, d)))
            L = lean_decision(G, trc[key], M)
            inc('lean=t' if L == (tl != 'FAIL') else 'lean!=t')
            inc('lean=d8' if L == (t8 != 'FAIL') else 'lean!=d8')
            if key in fullc and fullc[key] == 'TIMEOUT':
                inc('lean_full_timeout')
            elif key in fullc:
                inc('lean_full_run')
                inc('lean_full=trace+line5' if (fullc[key] == 'true') == L
                    else 'lean_full!=trace+line5')
        algs = dict(m=mm, t=tl, a=am)
        for k, v in algs.items():
            if v != 'FAIL' and v != truth:
                inc(f'wrong_{k}')
                note(f'wrong_{k}', r, (v, truth))
        # (b)
        refs = {k: lemma3(G, g, d, M, k) for k in ('lit', 'litv', 'mrg', 'mrgg')}
        for k, (s, eq) in refs.items():
            inc(f'{k}_{s}')
            if eq is not None and eq != truth:
                inc(f'{k}_eq25_wrong')
                note(f'{k}_eq25_wrong', r, (s, eq, truth))
        # (c), (d)
        sure_id = tl != 'FAIL'  # 't' is proved sound in Lean (idcStar_sound)
        need = any(s == 'NONID' for s, _ in refs.values()) or 'FAIL' in algs.values()
        wit = witness(G, g, d, wrng) if need else False
        if wit:
            inc('witness')
        for k in ('lit', 'litv', 'mrg', 'mrgg'):
            s = refs[k][0]
            if s == 'NONID' and sure_id:
                inc(f'{k}_NONID_but_t_succeeds')
                note(f'{k}_NONID_but_t_succeeds', r, (tl,))
            if s != 'NONID' and wit:
                inc(f'{k}_ID_but_witness')
                note(f'{k}_ID_but_witness', r)
            if s == 'NONID' and wit:
                inc(f'{k}_NONID_witnessed')
        for k, v in algs.items():
            ok = v != 'FAIL'
            s = refs['mrg'][0]
            inc(f'{k}_{"ok" if ok else "fail"}_mrg_{"NONID" if s == "NONID" else "ID"}')
            if not ok and s != 'NONID':
                note(f'{k}_fail_mrg_ID', r, {kk: str(vv) for kk, vv in algs.items()})
            if ok and wit:
                inc(f'{k}_ok_but_witness')
                note(f'{k}_ok_but_witness', r)
            if not ok:
                cert = 'witnessed' if wit else 'identifiable' if s != 'NONID' or tl != 'FAIL' \
                    else 'open'
                inc(f'{k}_fail_{cert}')
    for k in sorted(st):
        print(f'{k}: {st[k]}')
    named()
    for k in sorted(ex):
        for e in ex[k]:
            print(k, e)


if __name__ == '__main__':
    main()
