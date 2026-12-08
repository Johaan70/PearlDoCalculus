r"""Phase 4b, check C1: Lean's amended IDC* (`Ctf.idcStarA`, unit B4) against D12's oracle
(`phase4b_oracle.py`, `Decider.decide`), on D12's whole corpus.

Usage: python3 -I verification/phase4b_cross.py <root> [--lean N] [--budget S] [--cache F]
                                                     [--summary F]
  --lean N    evaluate Lean's idcStarA on N queries (every query where the two procedures
              differ, then a stratified sample); default 0
  --budget S  stop starting new Lean runs after S seconds (the run can be resumed with the
              same cache); default no limit
  --cache F   a file of Lean results, read and extended (one line per query)
  The recorded output is phase4b_cross_output.txt. Exit code 1 on an unexplained
  difference, a disagreement between Lean and the port, or a Lean error.

Why a port. Evaluating `idcStarA` in Lean (`#eval`, the interpreter) takes about 15 seconds
per query on average (from under 1 ms to over 100 s), almost all of it in `test4`'s
d-separation on the twin graph: D12's 38 817 queries would take about 150 CPU hours. So:
  1. **Port.** `run(..., LEAN)` is `idcStarA` written line by line on the oracle's
     primitives (the port of `ctfCheck` in `phase4_complete.py`, cross-checked against Lean
     in phase V; the frozen line-4 test `twin_move` of D9 and D11). It runs on the whole
     corpus, and every difference from the oracle is reported.
     A YES of one against an L1 or L2 NO of the other would be a contradiction (a YES is
     sound, and an L1 or L2 NO is exact), so a real error: it is reported as unexplained.
  2. **Explanation.** `run` has four switches, each one of the differences between the two
     procedures; the oracle is `run` with none and the port with all four. A difference is
     explained by the first switch, in the order below, after which the answer is the
     port's:
       order  the events stay in the order given (Lean's lists) instead of sorted and
              deduplicated after each step (the oracle); line 4 moves the first event
              that passes;
       s2     S2 in one pass, each event of gamma against the current rest
              (`dropImplied`), instead of repeated to a fixed point;
       zero   zeroQ(delta) every round and zeroQ(gamma' and delta) after S2 (`idcStarAN`),
              instead of zeroQ(delta) once and zeroQ(gamma and delta) before S2;
       fuel   at most len(delta) moves (`idcStarA`'s fuel), then line 5.
     `run` with no switch must give the oracle's own answer on every query (asserted).
  3. **Lean.** Lean's `idcStarA` (and, for NO, the check on both parts of `line5Pair`) is
     evaluated on every query where the port and the oracle differ, and on a sample,
     stratified by corpus and class, of the queries with at most LMAX = 5 Lean vertices
     (larger ones often take minutes each); it must agree with the port, class for class. A
     query that takes more than TLEAN seconds is recorded as a timeout.
The answers compared: YES, or NO with its class at line 5 (L1, L2, residual).
"""
import os
import random
import subprocess
import sys
import tempfile
import time
from collections import Counter, defaultdict

ROOT = os.path.abspath(sys.argv[1])
sys.path.insert(0, os.path.join(ROOT, 'verification'))
_argv = sys.argv
sys.argv = [_argv[0], os.path.join(ROOT, 'verification')]
import phase4b_oracle as O  # noqa: E402
import phase4_idc_reference as R  # noqa: E402
sys.argv = _argv

SWITCHES = ('order', 's2', 'zero', 'fuel')
LMAX = 5  # Lean vertices (observed and latent) of the sampled queries
TLEAN = 200  # seconds for one query in Lean
ORACLE = frozenset()
LEAN = frozenset(SWITCHES)


def s2_single(D, g, d):
    """`dropImpliedAux`: each event against the kept ones, the later ones and delta."""
    kept = []
    for i, e in enumerate(g):
        if not D.implied(kept + g[i + 1:] + list(d), e):
            kept.append(e)
    return kept


def run(D, gamma, delta, sw):
    """The procedure with the switches `sw`: ('YES', 'zero'|'one'|'vacuous'|'line5') or
    ('NO', 'L1'|'L2'|'residual'), and the pair at line 5."""
    G = D.G

    def nm(q):
        q = R.norm(G, q)
        if q is None or 'order' in sw:
            return q
        return sorted(set(q))

    d = nm(delta)
    if d is None:
        return 'YES', 'vacuous', None
    if 'zero' not in sw and D.check(d) == 'zero':
        return 'YES', 'vacuous', None
    g = nm(gamma)
    if g is None:
        return 'YES', 'zero', None
    fuel = len(delta) if 'fuel' in sw else None
    while True:
        if 'zero' in sw:
            if D.check(d) == 'zero':
                return 'YES', 'vacuous', None
            g = s2_single(D, g, d) if 's2' in sw else D.drop_implied(g, d)
            if D.check(g + d) == 'zero':
                return 'YES', 'zero', None
        else:
            if D.check(g + d) == 'zero':
                return 'YES', 'zero', None
            g = s2_single(D, g, d) if 's2' in sw else D.drop_implied(g, d)
        if not g:
            return 'YES', 'one', None
        if fuel == 0:
            break
        mv = D.twin_move(g, d)
        if mv is None:
            break
        ng, nd = nm(mv[0]), nm(mv[1])
        if nd is None:
            return 'YES', 'vacuous', None
        if ng is None:
            return 'YES', 'zero', None
        g, d = ng, nd
        if fuel is not None:
            fuel -= 1
    cd, cj = D.check(d), D.check(g + d)
    assert 'zero' not in (cd, cj), 'line 3 would have answered'
    if cd == 'ok' and cj == 'ok':
        return 'YES', 'line5', (g, d)
    if cd == 'ok':
        return 'NO', 'L1', (g, d)
    return ('NO', 'L2', (g, d)) if cj == 'ok' else ('NO', 'residual', (g, d))


def cls(a):
    return 'YES' if a[0] == 'YES' else a[1]


# ------------------------------------------------------------------ Lean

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

/-- Lean's answer: `YES`, or the class of `line5Pair` (`L1`, `L2`, `residual`). -/
def answer (n : ℕ) [NeZero n] (es rk lat g d : String) : String :=
  let G := mkG n (pairs es) (nats rk)
  let U : Finset (Fin n) := ((nats lat).map (Fin.ofNat n)).toFinset
  let γ := evs n g
  let δ := evs n d
  if idcStarA G U γ δ then "YES" else
    let p := line5Pair G U γ δ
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


def lean_line(key, G, g, d):
    """The query as Lean sees it: latents as roots after the observed vertices."""
    N = G.n + len(G.bi)
    es = [(p, v) for v in range(G.n) for p in G.pa[v]]
    for j, (a, b) in enumerate(G.bi):
        es += [(G.n + j, a), (G.n + j, b)]
    rk = [v + 1 for v in range(G.n)] + [0] * len(G.bi)

    def ev(q):
        return ';'.join(f"{v}:{','.join(f'{u}-{c}' for u, c in s)}:{x}" for (v, s, x) in q)
    return (f"{key}|{N}|{','.join(f'{a}-{b}' for a, b in es)}|{','.join(map(str, rk))}|"
            f"{','.join(map(str, range(G.n, N)))}|{ev(g)}|{ev(d)}")


def run_lean(lines, timeout):
    with tempfile.TemporaryDirectory() as tmp:
        data = os.path.join(tmp, 'data.txt')
        with open(data, 'w', encoding='utf-8') as fh:
            fh.write('\n'.join(lines) + '\n')
        fn = os.path.join(tmp, 'Cross.lean')
        with open(fn, 'w', encoding='utf-8') as fh:
            fh.write(LEAN_FILE.replace('DATA', data))
        try:
            r = subprocess.run(['lake', 'env', 'lean', fn], cwd=ROOT, capture_output=True,
                               text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            return None
    out = {}
    for ln in r.stdout.splitlines():
        if ln.startswith('R '):
            _, k, a = (ln.split(' ', 2) + [''])[:3]
            out[k] = a.strip()
    if r.returncode != 0:
        out['__error__'] = (r.stdout[-1500:] + r.stderr[-1500:]).strip()
    return out


# ------------------------------------------------------------------ the corpus and the run


def corpus():
    rows = [(f'd9-{r["i"]}-{r["j"]}', r['G'], r['g'], r['d']) for r in R.queries()]
    rows += [(f's-{k}', G, g, d) for k, (G, g, d) in enumerate(O.small_corpus())]
    return rows


def main():
    args = sys.argv[2:]
    opt = {a: args[i + 1] for i, a in enumerate(args) if a.startswith('--')}
    nlean = int(opt.get('--lean', 0))
    budget = float(opt.get('--budget', 1e18))
    cache = opt.get('--cache')
    t0 = time.time()
    rows = corpus()
    st, diffs, by = Counter(), [], defaultdict(list)
    deciders = {}
    for key, G, g, d in rows:
        D = deciders.setdefault((tuple(G.pa), tuple(G.bi)), O.Decider(G))
        orc = run(D, g, d, ORACLE)
        v, how, _, _ = D.decide(g, d)
        assert (v, how) == orc[:2], f'run() without switches differs from the oracle on {key}'
        port = run(D, g, d, LEAN)
        st[f'oracle {cls(orc)}'] += 1
        st[f'port {cls(port)}'] += 1
        if G.n + len(G.bi) <= LMAX:
            by[(key[0], cls(port))].append(key)
        if cls(orc) != cls(port):
            sw, why = set(), None
            for s in SWITCHES:
                sw.add(s)
                if cls(run(D, g, d, frozenset(sw))) == cls(port):
                    why = s
                    break
            # a YES (sound) against an L1 or L2 NO (exact) is a contradiction: a real error
            contra = {cls(orc), cls(port)} & {'L1', 'L2'} and 'YES' in (cls(orc), cls(port))
            if contra:
                why = None
            diffs.append((key, G.pa, G.bi, g, d, cls(orc), cls(port), why))
            st[f'difference {cls(orc)} -> {cls(port)}, ' +
               (f'explained by {why}' if why else 'CONTRADICTION')] += 1
    st['queries'] = len(rows)
    st['differences'] = len(diffs)
    st['seconds, port and oracle'] = int(time.time() - t0)
    for k in sorted(st):
        print(f'{k}: {st[k]}')
    for x in diffs:
        print('difference', x)
    bad = sum(1 for x in diffs if x[-1] is None)

    # Lean on a sample: every difference, then a stratified sample of the port's classes
    rng = random.Random(O.SEED + 5)
    want = [x[0] for x in diffs]
    strata = sorted(by)
    i = 0
    pools = {s: rng.sample(by[s], len(by[s])) for s in strata}
    while len(want) < nlean and any(pools.values()):
        s = strata[i % len(strata)]
        if pools[s]:
            k = pools[s].pop()
            if k not in want:
                want.append(k)
        i += 1
    want = want[:max(nlean, len(diffs))] if nlean else []
    done = {}
    if cache and os.path.exists(cache):
        with open(cache, encoding='utf-8') as fh:
            for ln in fh:
                k, a = ln.split()
                done[k] = a
    info = {key: (G, g, d) for key, G, g, d in rows}
    ports = {}
    t1 = time.time()
    todo = [k for k in want if k not in done]
    while todo and time.time() - t1 < budget:
        chunk, todo = todo[:1], todo[1:]
        res = run_lean([lean_line(k, *info[k]) for k in chunk], TLEAN)
        if res is None:
            res = {k: 'timeout' for k in chunk}
        if '__error__' in res:
            print('LEAN ERROR', res['__error__'])
            return 1
        for k in chunk:
            done[k] = res.get(k, 'missing')
            if cache:
                with open(cache, 'a', encoding='utf-8') as fh:
                    fh.write(f'{k} {done[k]}\n')
    lean_bad = 0
    evaluated = [k for k in want if k in done]
    for k in evaluated:
        if done[k] == 'timeout':
            st['Lean timeouts'] += 1
            continue
        G, g, d = info[k]
        D = deciders[(tuple(G.pa), tuple(G.bi))]
        p = ports.setdefault(k, cls(run(D, g, d, LEAN)))
        st2 = 'agree' if done[k] == p else 'DISAGREE'
        st[f'Lean {st2}'] += 1
        st[f'Lean {p}'] += 1
        if done[k] != p:
            lean_bad += 1
            print('LEAN DISAGREES', k, info[k][0].pa, info[k][0].bi, info[k][1], info[k][2],
                  'Lean', done[k], 'port', p)
    print(f'Lean timeouts ({TLEAN} s for one query): {st["Lean timeouts"]}')
    print(f'Lean evaluated on {len(evaluated)} of {len(want)} sampled queries '
          f'({len(diffs)} differences first): agree {st["Lean agree"]}, '
          f'disagree {st["Lean DISAGREE"]}; by class ' +
          ', '.join(f'{c} {st["Lean " + c]}' for c in ('YES', 'L1', 'L2', 'residual')))
    verdict = 'C1 OK' if not (bad or lean_bad) else 'C1 FAILED'
    if len(evaluated) < len(want):
        verdict += ' (Lean sample incomplete)'
    print(verdict, f'; unexplained differences {bad}; Lean disagreements {lean_bad}')
    if '--summary' in opt:
        with open(opt['--summary'], 'a', encoding='utf-8') as fh:
            fh.write(f'**{verdict}**: {len(rows)} queries, {len(diffs)} differences '
                     f'(unexplained {bad}); Lean on {len(evaluated)}, '
                     f'disagreements {lean_bad}\n')
    return 1 if bad or lean_bad else 0


if __name__ == '__main__':
    sys.exit(main())
