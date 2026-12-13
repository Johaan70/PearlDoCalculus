r"""Phase 4b, unit B14 (docs/design-phase4b.md, section "B14"): the repaired IDC*, `idcStarM`, ported
line by line from Lean's `Ctf.idcStarM` (PearlDoCalculus/Ctf/IdcMerged.lean), and its tests.

`idcStarM` is `idcStarA` with one more step, M, before line 4 in every round: the events of delta
are rewritten by make-cg's merges given the rest of delta, the events of gamma by the merges given
the rewritten delta and the rest of gamma, and delta then keeps only the events that are linked to
gamma through shared response functions (the rest cancels, Ctf/MergeDelta).

Usage:
  python3 -I verification/phase4b_b14.py verification [--units K] [--lean] [--lean-cache F]
      (about one minute, and 2 to 9 minutes a unit; Lean about 3 hours without the cache)
      1. The port without M is C1's port of idcStarA, on D12's whole corpus (asserted).
      2. Regression on D12's 38 817 queries: every YES of idcStarA stays YES; every new YES is
         listed and checked against the oracle (L1 and L2 are exact, and every residual query of
         D12 has a witness: a new YES there is a clash, and the run fails).
      3. The known suspects of B10 (B11's query on both graphs, B10's two test-run suspects, the
         suspect of the second run in both label versions, and those listed in the design note)
         must get YES.
      4. With --units K: B10's search (part A4, idcStarA) on K units, a fixed random sample of the
         units whose graph has the directed chain V0 -> V1 -> V2 -> V3 (where B11's and B15's
         mechanisms live), collecting the R suspects; each must get YES from idcStarM.
      --lean: Lean's idcStarM (#eval) on the queries of part 3 and a sample of D12 (two queries
         per corpus and class of the port, at most five Lean vertices), against the port; a query
         over 1 200 s is a timeout. --lean-cache F: earlier Lean answers, read and extended
         (phase4b_b14_lean.txt).
  python3 -I verification/phase4b_b14.py verification recheck DIR [--summary F]
      Every R suspect (explained or not) in the shard files of B10 runs (DIR, read recursively)
      is decided again with idcStarM; every one must get YES. Exit 1 if not.

The recorded output is phase4b_b14_output.txt.
"""
import itertools
import json
import os
import random
import subprocess
import sys
import tempfile
import time
from ast import literal_eval
from collections import Counter

HERE = os.path.abspath(sys.argv[1])
sys.path.insert(0, HERE)
_argv = sys.argv
sys.argv = [_argv[0], HERE]
import phase4b_oracle as O  # noqa: E402
sys.argv = _argv

P, R, C = O.P, O.R, O.C

# ------------------------------------------------------------------ the merges (Lean: mergedN)


class Merges:
    """make-cg's merges given the evidence E (a list of events), as Lean's `mergedN` and
    `forcedW` compute them on the latent DAG of the graph (latents n, n+1, ... as in C1)."""

    def __init__(self, CG, E):
        self.CG, self.E = CG, [(v, dict(s), x) for (v, s, x) in E]
        self.memo = {}

    def forced(self, n, w, s):
        """forcedW (mergedN n) E w s: the label s sets at w, else the value of the first event of
        E on w, not setting w, whose node is equal to w_s's (nodeW)."""
        sd = dict(s)
        if w in sd:
            return sd[w]
        for (v, t, x) in self.E:
            if v == w and w not in t and self.node(n, w, s, tuple(sorted(t.items()))):
                return x
        return None

    def node(self, n, w, s, t):
        """nodeW (mergedN n) w s t: neither sets w, and every parent is merged."""
        if w in dict(s) or w in dict(t):
            return False
        return all(self.merged(n, p, s, t) for p in self.CG.pa[w])

    def merged(self, n, w, s, t):
        """mergedN n w s t."""
        k = (n, w, s, t)
        if k not in self.memo:
            if n == 0:
                r = False
            else:
                fs, ft = self.forced(n - 1, w, s), self.forced(n - 1, w, t)
                r = (fs is not None and ft is not None and fs == ft) or self.node(n - 1, w, s, t)
            self.memo[k] = r
        return self.memo[k]


def rw_atom(CG, E, a):
    """Lean's `rwAtom`: the subscript gets, at each observed strict ancestor of the event's vertex
    in G with the subscript's incoming edges cut, the value the merges force there; then it is
    minimized. Kept only if mergedN says the two copies are merged."""
    v, s, x = a
    sd = dict(s)
    if v in sd:
        return a
    M = Merges(CG, E)
    N = CG.N
    t = dict(sd)
    for w in C.anc_cut(CG, set(sd), v):
        if w != v and w not in sd and w not in CG.Uset:
            c = M.forced(N, w, s)
            if c is not None:
                t[w] = c
    t2 = tuple(sorted(C.minimize(CG, C.fz(t), v)))
    return (v, t2, x) if M.merged(N, v, s, t2) else a


def rw_seq(CG, fixed, todo):
    """Lean's `rwSeq fixed [] todo`: each event in turn, with evidence fixed, the events done (as
    rewritten) and the events still to do."""
    done = []
    for i, e in enumerate(todo):
        done.append(rw_atom(CG, list(fixed) + done + list(todo[i + 1:]), e))
    return done


def reads(CG, a):
    """Lean's `readsAt G a.sub a.v`: the ancestors in G with the subscript's incoming edges cut,
    outside the subscript (latents included)."""
    v, s, _ = a
    X = set(dict(s))
    return C.anc_cut(CG, X, v) - X


def split(CG, g, d):
    """Lean's `splitA`: the events of delta linked to gamma through shared response functions
    (the closure, |delta| rounds), and the others."""
    Rs = set().union(*(reads(CG, e) for e in g)) if g else set()
    for _ in range(len(d)):
        Rs = Rs | set().union(*[reads(CG, e) for e in d if reads(CG, e) & Rs])
    return [e for e in d if reads(CG, e) & Rs], [e for e in d if not reads(CG, e) & Rs]


def merge_step(CG, g, d):
    """Lean's `mergeStep`: (gamma1, delta_a), or (gamma1, delta1) if the split is not disjoint."""
    d1 = rw_seq(CG, [], d)
    g1 = rw_seq(CG, d1, g)
    da, db = split(CG, g1, d1)
    rg = set().union(*(reads(CG, e) for e in g1 + da)) if g1 + da else set()
    rb = set().union(*(reads(CG, e) for e in db)) if db else set()
    return (g1, da) if not rg & rb else (g1, d1)


# ------------------------------------------------------------------ the procedure


def s2_single(D, g, d):
    """`dropImpliedAux`, as C1's port: each event against the kept ones, the later ones and delta."""
    kept = []
    for i, e in enumerate(g):
        if not D.implied(kept + g[i + 1:] + list(d), e):
            kept.append(e)
    return kept


def run(D, gamma, delta, merge=True):
    """Lean's `idcStarM` (`merge`) or `idcStarA` (not `merge`), as C1's port with all four
    switches: ('YES', 'vacuous'|'zero'|'one'|'line5') or ('NO', 'L1'|'L2'|'residual'), the pair
    at line 5, and the number of moves."""
    G = D.G
    d = R.norm(G, delta)
    if d is None:
        return 'YES', 'vacuous', None, 0
    g = R.norm(G, gamma)
    if g is None:
        return 'YES', 'zero', None, 0
    fuel, moves = len(delta), 0
    M_CHANGED[0] = M_CHANGED[1] = False
    while True:
        if D.check(d) == 'zero':
            return 'YES', 'vacuous', None, moves
        g = s2_single(D, g, d)
        if D.check(g + d) == 'zero':
            return 'YES', 'zero', None, moves
        if not g:
            return 'YES', 'one', None, moves
        if merge:
            g2, d2 = merge_step(D.CG, g, d)
            M_CHANGED[0] = M_CHANGED[0] or g2 != g or any(e not in d for e in d2)
            M_CHANGED[1] = M_CHANGED[1] or len(d2) < len(d)
            g, d = g2, d2
        if fuel == 0:
            break
        mv = D.twin_move(g, d)
        if mv is None:
            break
        ng, nd = R.norm(G, mv[0]), R.norm(G, mv[1])
        if nd is None:
            return 'YES', 'vacuous', None, moves
        if ng is None:
            return 'YES', 'zero', None, moves
        g, d = ng, nd
        fuel -= 1
        moves += 1
    cd, cj = D.check(d) != 'fail', D.check(g + d) != 'fail'  # ctfCheck = zeroQ || def6
    if cd and cj:
        return 'YES', 'line5', (g, d), moves
    if cd:
        return 'NO', 'L1', (g, d), moves
    return ('NO', 'L2', (g, d), moves) if cj else ('NO', 'residual', (g, d), moves)


M_CHANGED = [False, False]  # in the last run: M rewrote an event; M dropped events of delta


def decide_m(D, gamma, delta):
    """`idcStarM`, with the answer in the form of the oracle's `Decider.decide`."""
    return run(D, gamma, delta, True)


def cls(a):
    return 'YES' if a[0] == 'YES' else a[1]


def order_free(D, g, d, rng):
    """M on the events in the given order, reversed, and shuffled: the same sets of events.
    Only where M runs, after lines 1-3: None if delta or gamma and delta is zeroQ (then the
    evidence may hold two merged copies with different labels, B14.3's exception)."""
    g, d = R.norm(D.G, g), R.norm(D.G, d)
    if g is None or d is None or D.check(d) == 'zero' or D.check(g + d) == 'zero':
        return None
    outs = set()
    for k in range(3):
        g2, d2 = list(g), list(d)
        if k == 1:
            g2, d2 = g2[::-1], d2[::-1]
        if k == 2:
            rng.shuffle(g2)
            rng.shuffle(d2)
        a, b = merge_step(D.CG, g2, d2)
        outs.add((frozenset(a), frozenset(b)))
    return len(outs) == 1


# ------------------------------------------------------------------ the tests

KNOWN = [  # (name, pa, bi, gamma, delta): B10's suspects, decided by hand or in Lean
    ("B11's query, chain", [[], [0], [1], [2]], [],
     [(3, ((1, 0),), 1)], [(1, ((0, 0),), 0), (2, ((0, 0),), 0), (2, ((0, 1),), 1)]),
    ("B11's query, chain03", [[], [0], [1], [2]], [(0, 3)],
     [(3, ((1, 0),), 1)], [(1, ((0, 0),), 0), (2, ((0, 0),), 0), (2, ((0, 1),), 1)]),
    ("B10 test run, suspect 1", [[], [0], [1], [2]], [(0, 3)],
     [(0, (), 1), (3, (), 1)], [(2, ((0, 1),), 0), (2, ((1, 0),), 1)]),
    ("B10 test run, suspect 2", [[], [0], [0, 1], [2]], [],
     [(1, ((0, 0),), 1), (3, ((0, 0),), 1)], [(2, ((0, 0), (1, 1)), 1), (2, ((1, 0),), 0)]),
    ("B15, (a, b) = (0, 1)", [[], [0], [1], [0, 1, 2]], [(0, 2), (1, 3)],
     [(0, (), 0)], [(1, ((0, 0),), 0), (2, ((0, 0),), 0), (3, ((0, 1), (1, 0)), 0)]),
    ("B15, (a, b) = (1, 0)", [[], [0], [1], [0, 1, 2]], [(0, 2), (1, 3)],
     [(0, (), 1)], [(1, ((0, 1),), 0), (2, ((0, 1),), 0), (3, ((0, 0), (1, 0)), 0)]),
]

DEC = {}


def decider(pa, bi):
    key = (tuple(map(tuple, pa)), tuple(map(tuple, bi)))
    if key not in DEC:
        DEC[key] = O.Decider(P.ADMG(len(pa), [list(p) for p in pa], [tuple(b) for b in bi]))
    return DEC[key]


def values_ok(D, g, d, ans, rng, k=12):
    """A YES: the value through the line-5 pair equals P(gamma | delta) in k random binary models
    (exact; phase4b_oracle.check_yes). Returns (agree, compared)."""
    agree = n = 0
    for _ in range(k):
        M = P.SCM(D.G, rng)
        r = O.check_yes(D, g, d, ans[1], ans[2], M)
        if r is not None:
            n += 1
            agree += bool(r)
    return agree, n


def corpus():
    rows = [(f'd9-{r["i"]}-{r["j"]}', r['G'], r['g'], r['d']) for r in R.queries()]
    rows += [(f's-{k}', G, g, d) for k, (G, g, d) in enumerate(O.small_corpus())]
    return rows


def regression(st, out):
    """Parts 1 and 2."""
    sys.argv = [_argv[0], os.path.dirname(HERE)]
    import phase4b_cross as X  # C1's port; reads the repository root from argv
    sys.argv = _argv
    t0, deciders, new, lost = time.time(), {}, [], []
    orng = random.Random(O.SEED + 18)
    st['M depends on the order of the events'] += 0
    for key, G, g, d in corpus():
        D = deciders.setdefault((tuple(G.pa), tuple(G.bi)), O.Decider(G))
        a = run(D, g, d, False)
        c1 = X.run(D, g, d, X.LEAN)
        assert a[:2] == c1[:2] and (a[2] == c1[2] or a[0] == 'YES'), f'port differs from C1 on {key}'
        m = run(D, g, d, True)
        st['M rewrote an event (some round)'] += M_CHANGED[0]
        st['M dropped events of delta (some round)'] += M_CHANGED[1]
        st[f'idcStarA {cls(a)}'] += 1
        st[f'idcStarM {cls(m)}'] += 1
        if cls(a) != cls(m):
            st[f'changed {cls(a)} -> {cls(m)}'] += 1
        if a[0] == 'YES' and m[0] != 'YES':
            lost.append((key, G.pa, G.bi, g, d, cls(a), cls(m)))
        if a[0] != 'YES' and m[0] == 'YES':
            new.append((key, G, g, d, a, m))
        free = order_free(D, g, d, orng)
        st['order test: ' + {None: 'skipped (zeroQ)', True: 'M independent of the order',
                             False: 'M DEPENDS on the order'}[free]] += 1
        if free is False:
            st['M depends on the order of the events'] += 1
            out.append(f'  M depends on the order: {key} gamma {g} delta {d}')
    st['queries'] = sum(st[f'idcStarA {c}'] for c in ('YES', 'L1', 'L2', 'residual'))
    st['seconds, regression'] = int(time.time() - t0)
    clash = []
    rng = random.Random(O.SEED + 14)
    for key, G, g, d, a, m in new:
        D = deciders[(tuple(G.pa), tuple(G.bi))]
        why = 'L1 or L2 is exact' if cls(a) in ('L1', 'L2') else None
        if why is None:
            w = O.find_witness(D, g, d, a[2], random.Random(repr((key, g, d))))
            why = w and f'witness {w}'
        out.append(f'  new YES {key}: pa {G.pa} bi {G.bi} gamma {g} delta {d}: idcStarA {cls(a)}, '
                   f'idcStarM {m[:2]}, pair {m[2]}' + (f'; CLASH: {why}' if why else ''))
        if why:
            clash.append(key)
        else:
            ok, n = values_ok(D, g, d, m, rng)
            out.append(f'    value through the pair right in {ok} of {n} random models')
            if ok != n:
                clash.append(key)
    for x in lost:
        out.append(f'  YES LOST {x}')
    st['new YES'] = len(new)
    st['YES lost'] = len(lost)
    st['clashes'] = len(clash)
    return not lost and not clash and not st['M depends on the order of the events']


def known(st, out):
    """Part 3."""
    good, rng = True, random.Random(O.SEED + 15)
    for name, pa, bi, g, d in KNOWN:
        D = decider(pa, bi)
        a, m = run(D, g, d, False), run(D, g, d, True)
        ok, n = values_ok(D, g, d, m, rng) if m[0] == 'YES' else (0, 0)
        out.append(f'  {name}: idcStarA {cls(a)}, idcStarM {m[:2]}, pair {m[2]}; value right in '
                   f'{ok} of {n} random models')
        free = order_free(D, g, d, rng) is not False
        good = good and m[0] == 'YES' and ok == n > 0 and free
        st['known suspects, M independent of the order'] += free
        st['known suspects'] += 1
        st['known suspects, YES'] += m[0] == 'YES'
    return good


def sample_units(K, out, st):
    """Part 4: B10's part A4 with idcStarA on K units; its R suspects must get YES from idcStarM."""
    sys.argv = [_argv[0], HERE]
    import phase4b_four as B
    sys.argv = _argv
    units = []
    for pa, bi in B.graphs():
        if not (0 in pa[1] and 1 in pa[2] and 2 in pa[3]):
            continue  # B11's and B15's mechanisms need a directed chain V0 -> V1 -> V2 -> V3
        ev = B.events(P.ADMG(4, [list(p) for p in pa], bi))
        units += [((pa, bi), i) for i, e in enumerate(ev) if B.zero(e)]
    rows, t0 = [], time.time()
    for u in random.Random(1414).sample(units, K):
        s, bad = B.part_a(u, 'A4')
        st.update({f'A4 sample: {k}': v for k, v in s.items() if 'case D' in k or k.endswith('queries')})
        rows += [b for b in bad if b[0] in ('R', 'R, B11', 'R, B11 with gamma')]
    st['A4 sample: units'] = K
    st['A4 sample: seconds'] = int(time.time() - t0)
    return recheck_rows(rows, st, out, 'A4 sample')


def recheck_rows(rows, st, out, tag):
    good = True
    rng = random.Random(O.SEED + 16)
    for kind, _, pa, bi, g, d, _ in rows:
        D = decider(pa, bi)
        g, d = literal_eval(g), literal_eval(d)
        m = run(D, g, d, True)
        if order_free(D, g, d, rng) is False:
            good = False
            st[f'{tag}: M depends on the order'] += 1
        st[f'{tag}: {kind}'] += 1
        st[f'{tag}: {kind}, idcStarM {cls(m)}'] += 1
        if m[0] != 'YES':
            good = False
            out.append(f'  NOT YES ({kind}): pa {pa} bi {bi} gamma {g} delta {d}: {m}')
        elif st[f'{tag}: values checked'] < 200:
            ok, n = values_ok(D, g, d, m, rng, 4)
            st[f'{tag}: values checked'] += 1
            st[f'{tag}: values wrong'] += ok != n
            good = good and ok == n
    return good


def recheck(d, opt):
    rows, files = [], 0
    for root, _, fs in os.walk(d):
        for f in sorted(fs):
            if f.endswith('.json'):
                with open(os.path.join(root, f), encoding='utf-8') as fh:
                    x = json.load(fh)
                files += 1
                rows += [b for b in x['list'] if b[0] in ('R', 'R, B11', 'R, B11 with gamma')]
    st, out = Counter(), []
    good = recheck_rows(rows, st, out, 'recheck')
    text = '\n'.join([f'shard files: {files}'] + [f'{k}: {st[k]}' for k in sorted(st)] + out[:200])
    last = f'B14 recheck: {len(rows)} R suspects, ' + ('every one YES under idcStarM' if good
                                                       else 'NOT ALL YES')
    print(text)
    print(last)
    if '--summary' in opt:
        with open(opt['--summary'], 'a', encoding='utf-8') as fh:
            fh.write(f'**{last}**\n\n```\n{text}\n```\n')
    return 0 if good and rows else 1


def main():
    args = sys.argv[2:]
    opt = {a: args[i + 1] if i + 1 < len(args) else '' for i, a in enumerate(args)
           if a.startswith('--')}
    if args and args[0] == 'recheck':
        return recheck(args[1], opt)
    st, out = Counter(), []
    print('== 1, 2: regression on D12 ==', flush=True)
    ok2 = regression(st, out)
    print('== 3: known suspects ==', flush=True)
    ok3 = known(st, out)
    ok4 = True
    if '--units' in opt:
        print('== 4: B10 part A4 on a sample of units ==', flush=True)
        ok4 = sample_units(int(opt['--units']), out, st)
    ok5 = True
    if '--lean' in opt:
        print('== 5: Lean ==', flush=True)
        ok5 = lean_check(st, out, cache=opt.get('--lean-cache') or None)
    for k in sorted(st):
        print(f'{k}: {st[k]}')
    print('\n'.join(out))
    good = ok2 and ok3 and ok4 and ok5
    print('B14:', 'OK' if good else 'FAILED',
          f'(regression {ok2}, known {ok3}, A4 sample {ok4}, Lean {ok5})')
    return 0 if good else 1


LEAN_FILE = r"""import PearlDoCalculus
open PearlDoCalculus PearlDoCalculus.Ctf

def mkG (n : ℕ) (es : List (ℕ × ℕ)) (rk : List ℕ) : DAG (Fin n) where
  edge u v := (u.val, v.val) ∈ es ∧ rk.getD u.val 0 < rk.getD v.val 0
  decEdge := fun _ _ => inferInstance
  rank v := rk.getD v.val 0
  rank_strict_mono := fun _ _ h => h.2

def sb {n : ℕ} (l : List (ℕ × ℕ)) : SInterv (Fin n) := fun v => (l.find? (·.1 = v.val)).map (·.2)
def pairs (s : String) : List (ℕ × ℕ) :=
  (s.splitOn ",").filterMap fun p => match p.splitOn "-" with
    | [a, b] => some (a.toNat!, b.toNat!)
    | _ => none
def nats (s : String) : List ℕ :=
  (s.splitOn ",").filterMap fun a => if a.isEmpty then none else some a.toNat!
def evs (n : ℕ) [NeZero n] (s : String) : SQuery (Fin n) :=
  (s.splitOn ";").filterMap fun e => match e.splitOn ":" with
    | [v, sub, x] => some ⟨Fin.ofNat n v.toNat!, sb (pairs sub), x.toNat!⟩
    | _ => none

/-- The pair that line 5 of `idcStarM` receives (this test only). -/
def pairM {n : ℕ} (G : DAG (Fin n)) (U : Finset (Fin n)) :
    ℕ → SQuery (Fin n) → SQuery (Fin n) → SQuery (Fin n) × SQuery (Fin n)
  | 0, γ, δ => mergeStep G U (dropImplied G U γ δ) δ
  | k + 1, γ, δ =>
    let p := mergeStep G U (dropImplied G U γ δ) δ
    match p.2.find? (test4 G U p.1 p.2) with
    | some e => pairM G U k (step4 G p.1 p.2 e).1 (step4 G p.1 p.2 e).2
    | none => p

def answer (n : ℕ) [NeZero n] (es rk lat g d : String) : String :=
  let G := mkG n (pairs es) (nats rk)
  let U : Finset (Fin n) := ((nats lat).map (Fin.ofNat n)).toFinset
  let γ := evs n g
  let δ := evs n d
  if idcStarM G U γ δ then "YES" else
    let p := pairM G U δ.length γ δ
    match ctfCheck G U p.2, ctfCheck G U (p.1 ++ p.2) with
    | true, false => "L1"
    | false, true => "L2"
    | false, false => "residual"
    | true, true => "line5-both-pass"

#eval show IO Unit from do
  for l in ← IO.FS.lines "DATA" do
    match l.splitOn "|" with
    | [i, n, es, rk, lat, g, d] =>
      let r := match n.toNat! with
        | 0 => "bad"
        | k + 1 => answer (k + 1) es rk lat g d
      IO.println s!"R {i} {r}"
    | _ => IO.println "R bad-line"
"""
TLEAN = 1200


def lean_check(st, out, per_class=2, cache=None):
    """Lean's `idcStarM` (#eval) against the port: the known suspects, and a sample of D12 with
    at most five Lean vertices, `per_class` queries for each class of the port. `cache`: a file
    of earlier Lean answers (key, answer, seconds; tab-separated), read and extended."""
    done = {}
    if cache and os.path.exists(cache):
        with open(cache, encoding='utf-8') as fh:
            for ln in fh:
                k, a, sec = ln.rstrip('\n').split('\t')
                done[k] = (a, sec)
    sys.argv = [_argv[0], os.path.dirname(HERE)]
    import phase4b_cross as X
    sys.argv = _argv
    todo = [(name, P.ADMG(len(pa), [list(p) for p in pa], [tuple(b) for b in bi]), g, d)
            for name, pa, bi, g, d in KNOWN]
    by, rng = {}, random.Random(O.SEED + 17)
    for key, G, g, d in corpus():
        if G.n + len(G.bi) <= 5:
            by.setdefault(key[0] + ' ' + cls(run(decider(G.pa, G.bi), g, d, True)), []).append(
                (key, G, g, d))
    for k in sorted(by):
        todo += rng.sample(by[k], min(per_class, len(by[k])))
    good = True
    for key, G, g, d in todo:
        port = cls(run(decider(G.pa, G.bi), g, d, True))
        if key in done:
            lean, sec = done[key]
            tag = 'agree' if lean == port else 'timeout' if lean == 'timeout' else 'DISAGREE'
            st[f'Lean {tag}'] += 1
            good = good and tag != 'DISAGREE'
            out.append(f'  Lean {key}: Lean {lean}, port {port} ({sec} s, from the cache)')
            continue
        with tempfile.TemporaryDirectory() as tmp:
            data = os.path.join(tmp, 'data.txt')
            with open(data, 'w', encoding='utf-8') as fh:
                fh.write(X.lean_line('q', G, g, d) + '\n')
            fn = os.path.join(tmp, 'B14.lean')
            with open(fn, 'w', encoding='utf-8') as fh:
                fh.write(LEAN_FILE.replace('DATA', data))
            t0 = time.time()
            try:
                r = subprocess.run(['lake', 'env', 'lean', fn], cwd=os.path.dirname(HERE),
                                   capture_output=True, text=True, timeout=TLEAN)
                lines = [ln.split(' ', 2)[2].strip() for ln in r.stdout.splitlines()
                         if ln.startswith('R ')]
                lean = lines[0] if lines and r.returncode == 0 else 'error: ' + (
                    r.stdout[-500:] + r.stderr[-500:]).strip()
            except subprocess.TimeoutExpired:
                lean = 'timeout'
        tag = 'agree' if lean == port else 'timeout' if lean == 'timeout' else 'DISAGREE'
        st[f'Lean {tag}'] += 1
        good = good and tag != 'DISAGREE'
        out.append(f'  Lean {key}: Lean {lean}, port {port} ({int(time.time() - t0)} s)')
        if cache:
            with open(cache, 'a', encoding='utf-8') as fh:
                fh.write(f'{key}\t{lean}\t{int(time.time() - t0)}\n')
    return good


if __name__ == '__main__':
    sys.exit(main())
