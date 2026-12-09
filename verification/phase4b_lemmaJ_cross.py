r"""Phase 4b, unit B6 (docs/design-phase4b.md, Progress v4.416): Lean's case test of lemma J
(`Ctf.caseJ`, `Ctf/LemmaJ.lean`) against phase4b_r_cases.py's classification of D12's residual
queries into case J and case D.

Usage: python3 -I verification/phase4b_lemmaJ_cross.py . [--pairs N] [--full N] [--jobs J]
                                                         [--timeout T] [--seed S]
  --pairs N  evaluate `caseJ` on the line-5 pair (gamma', delta') of N residual queries, the
             pair that phase4b_r_cases.py classifies (default: all 8 219)
  --full N   on N further residual queries (a sample, at most 4 Lean vertices), let Lean
             compute everything: `idcStarA` must be NO, and `caseJ` is evaluated on Lean's
             own `line5Pair` (default 0; slow, as `idcStarA` runs line 4's test)
  --jobs J   Lean processes in parallel (default 4); --timeout T seconds per query (600)
  --part K M only the selected queries whose index is K modulo M (to run in parts)
  --why      no Lean: for the queries of Python's case D, which form of `caseJ` holds, by
             the port (an end of a failed pair, or a middle vertex), and whether the port's
             own chain has that middle vertex
  The recorded output is phase4b_lemmaJ_cross_output.txt. Exit 1 if a query of case J gets
  D from Lean, or if Lean fails.

Python's case J: some chain model of the joint, built by the port of phase 4 as in
phase4b_r_cases.py, gives delta' a positive probability with c = false. Lean's `caseJ` is a
computable sufficient condition for that, proved sound (`exists_chain_unread`,
`not_idcCond_of_caseJ`): a failed Definition 6 pair with an end that delta' does not read, or
a middle vertex sharing latents with both ends with a variable that delta' does not read. So
Lean's J on a Python case-D query is no contradiction (another chain than the port's); it is
counted. Lean's D on a case-J query is a failure of the cross-check.
"""
import os
import queue
import random
import sys
import threading
from collections import Counter

ROOT = os.path.abspath(sys.argv[1])
VER = os.path.join(ROOT, 'verification')
sys.path.insert(0, VER)
_argv = sys.argv
sys.argv = [_argv[0], ROOT]
import phase4b_cross_full as F  # noqa: E402
sys.argv = [_argv[0], VER]
import phase4b_r_cases as RC  # noqa: E402
sys.argv = _argv
O, X = RC.O, F.X
import phase4_complete as C  # noqa: E402

HEADER = F.HEADER.replace('import PearlDoCalculus.Ctf.IdcAmended\n',
                          'import PearlDoCalculus.Ctf.LemmaJ\n') + r'''
/-- `caseJ` on a given pair. -/
def caseAns (n : ℕ) [NeZero n] (es rk lat g d : String) : String :=
  let G := mkG n (pairs es) (nats rk)
  let U : Finset (Fin n) := ((nats lat).map (Fin.ofNat n)).toFinset
  if caseJ G U (evs n g) (evs n d) then "J" else "D"

/-- `idcStarA`, then `caseJ` on Lean's own `line5Pair`. -/
def fullAns (n : ℕ) [NeZero n] (es rk lat g d : String) : String :=
  let G := mkG n (pairs es) (nats rk)
  let U : Finset (Fin n) := ((nats lat).map (Fin.ofNat n)).toFinset
  let γ := evs n g
  let δ := evs n d
  if idcStarA G U γ δ then "YES" else
    let p := line5Pair G U γ δ
    if caseJ G U p.1 p.2 then "J" else "D"
'''


def lean_file(out, items):
    """One `#eval` per query; keys starting with 'p' use caseAns, with 'f' fullAns."""
    lines = [HEADER, 'def say (k a : String) : IO Unit :=',
             f'  IO.FS.withFile "{out}" .append fun h => h.putStrLn (k ++ " " ++ a)', '']
    for line in items:
        k, n, es, rk, lat, g, d = line.split('|')
        fn = 'caseAns' if k.startswith('p') else 'fullAns'
        lines.append(f'#eval say "{k}" ({fn} ({int(n) - 1} + 1) "{es}" "{rk}" "{lat}" '
                     f'"{g}" "{d}")')
    return '\n'.join(lines) + '\n'


F.lean_file = lean_file


def run_all(items, jobs, timeout, batch=40):
    """Every item, in batches, `jobs` Lean processes at a time; {key: answer}."""
    q, got, lock = queue.Queue(), {}, threading.Lock()
    for mode, size in (('p', batch), ('f', 2)):
        its = [ln for ln in items if ln.startswith(mode)]
        for i in range(0, len(its), size):
            q.put(its[i:i + size])

    def worker():
        while True:
            try:
                b = q.get_nowait()
            except queue.Empty:
                return
            res, rest = F.run_batch(b, timeout, float('inf'))
            with lock:
                got.update(res)
                done = len(got)
            if rest:
                q.put([ln for ln in b if ln.split('|', 1)[0] in rest])
            print(f'  {done} / {len(items)}', file=sys.stderr, flush=True)
    ts = [threading.Thread(target=worker) for _ in range(jobs)]
    for t in ts:
        t.start()
    for t in ts:
        t.join()
    return got


LMAX = 4  # Lean vertices (observed and latent) of the full-mode sample


def why_forms(D, g1, d1):
    """The forms of `caseJ` that hold, computed with the port: 'end' (an end of a failed
    pair that delta' does not read), 'middle, ends linked directly' or 'middle' (a third
    vertex sharing latents with both ends, with a variable that delta' does not read)."""
    G = D.G
    ch = C.Check(D.CG, [(v, dict(s), x) for (v, s, x) in g1 + d1])
    ch.run()
    chd = C.Check(D.CG, [(v, dict(s), x) for (v, s, x) in d1])
    chd.run()
    cm = C.Countermodels(ch, None)
    read = {(W, cm.tup(W, t)) for (W, t) in chd.vars}

    def un(k):
        return (k[0], cm.tup(*k)) not in read

    def adj(a, b):
        return any(a in e and b in e for e in G.bi)
    forms = set()
    for (_, k, k2, _) in ch.bads:
        if un(k) or un(k2):
            forms.add('end')
        if k[0] != k2[0]:
            for k3 in ch.vars:
                if k3[0] not in (k[0], k2[0]) and adj(k[0], k3[0]) and adj(k3[0], k2[0]) \
                        and un(k3):
                    forms.add('middle, ends linked directly' if adj(k[0], k2[0]) else 'middle')
    return tuple(sorted(forms))


def opt(name, default):
    return int(sys.argv[sys.argv.index(name) + 1]) if name in sys.argv else default


def main():
    npairs, nfull = opt('--pairs', 10 ** 9), opt('--full', 0)
    jobs, timeout = opt('--jobs', 4), opt('--timeout', 600)
    rng = random.Random(opt('--seed', 416))
    rows = [('d9', r['G'], r['g'], r['d']) for r in O.d9_rows()]
    rows += [('small', G, g, d) for (G, g, d) in O.small_corpus()]
    res, deciders = [], {}
    for name, G, g, d in rows:
        D = deciders.setdefault((tuple(G.pa), tuple(G.bi)), O.Decider(G))
        _, how, pair, _ = D.decide(g, d)
        if how != 'residual':
            continue
        case = RC.case_of(D, pair[0], pair[1])[0]
        res.append((name, G, g, d, pair, case))
    print(f'residual queries: {len(res)}; Python case J: {sum(r[5] == "J" for r in res)}')
    if '--why' in sys.argv:
        st = Counter(why_forms(O.Decider(r[1]), *r[4]) for r in res if r[5] == 'D')
        for k in sorted(st):
            print(f'Python case D, forms of caseJ by the port {k}: {st[k]}')
        return 0
    idx = list(range(len(res)))
    pidx = idx if npairs >= len(res) else sorted(rng.sample(idx, npairs))
    small = [i for i in idx if res[i][1].n + len(res[i][1].bi) <= LMAX]
    fidx = sorted(rng.sample(small, min(nfull, len(small))))
    if '--part' in sys.argv:
        k, m = opt('--part', 0), int(sys.argv[sys.argv.index('--part') + 2])
        pidx = [i for i in pidx if i % m == k]
        fidx = [i for i in fidx if i % m == k]
    items = [X.lean_line(f'p{i}', res[i][1], *res[i][4]) for i in pidx]
    items += [X.lean_line(f'f{i}', res[i][1], res[i][2], res[i][3]) for i in fidx]
    got = run_all(items, jobs, timeout)
    st, bad = Counter(), []
    for mode, ids in (('pair', pidx), ('full', fidx)):
        for i in ids:
            a = got.get(f'{mode[0]}{i}', 'missing')
            a = a if a in ('J', 'D', 'YES', 'timeout') else 'error'
            st[(mode, res[i][0], f'Python {res[i][5]}', f'Lean {a}')] += 1
            if (res[i][5] == 'J' and a == 'D') or a in ('error', 'YES'):
                bad.append((mode, i, res[i][0], res[i][1].pa, res[i][1].bi, res[i][4], a,
                            got.get(f'{mode[0]}{i}', '')[:300]))
    print(f'pair mode: {len(pidx)} queries; full mode: {len(fidx)} queries (at most {LMAX} Lean '
          'vertices)')
    for k in sorted(st):
        print(' '.join(k) + f': {st[k]}')
    for mode in ('p', 'f'):
        ts = sorted(v for k, v in F.SECS.items() if k.startswith(mode))
        if ts:
            print(f'Lean seconds per query ({"pair" if mode == "p" else "full"} mode, as the '
                  f'runner saw them): median {ts[len(ts) // 2]}, max {ts[-1]}, '
                  f'total {round(sum(ts))}')
    for b in bad:
        print('FAIL', b)
    print('OK' if not bad else 'FAILED')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
