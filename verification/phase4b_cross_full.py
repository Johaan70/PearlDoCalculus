r"""Phase 4b, check C3 (docs/design-phase4b.md, Progress v4.414): Lean's idcStarA on every query
of D12's corpus (38 817) against the Python port of check C1 (phase4b_cross.py), in shards on
GitHub Actions (.github/workflows/lean-cross-full.yml, started by hand only).
Check C5 (section "B14", B14.8): with --decider m, Lean's idcStarM against its port
(phase4b_b14.run), the class of a NO read from `line5PairM`
(.github/workflows/lean-cross-m.yml, started by hand only).

Usage:
  python3 -I verification/phase4b_cross_full.py . shard K N OUT [--limit L] [--jobs J]
          [--timeout T] [--budget S] [--batch B] [--decider a|m]
      Shard K of N (0 <= K < N) holds the queries whose index in the corpus is K modulo N,
      smallest graphs first. OUT's first JSON line describes the shard; then one line per
      query: the key, the number of Lean vertices, the seconds Lean took (as the runner saw
      them), the port's class (YES, L1, L2, residual) and Lean's answer, or
      'timeout' (one query over T seconds, default 600), 'skipped' (the shard's wall budget
      S seconds was used up, default 16200) or 'error' (Lean failed; the message is kept).
      --limit L: only the first L queries of the shard (a test). --jobs J: Lean processes in
      parallel (default: the number of CPUs). --batch B: queries per Lean process (default 20).
      --only F (a rerun, check C4): the corpus is cut down to the keys listed in F first.
      --decider m: Lean's idcStarM and the port of B14 (default a: idcStarA and C1's port).
  python3 -I verification/phase4b_cross_full.py . pending DIR OUT
      Writes to OUT the keys of the queries that timed out or were skipped in the results
      under DIR (the reports of earlier runs), one per line. Exit 1 if there is none.
  python3 -I verification/phase4b_cross_full.py . merge DIR [--shards N] [--summary F]
          [--previous P] [--state F]
      Reads every *.jsonl under DIR (and, for a rerun, under P: the earlier runs, whose
      timeouts DIR's answers replace) and reports, by the port's class, how many queries agree,
      disagree, timed out, were skipped or failed, and every disagreement and error. Exit 1
      if any query disagrees or failed, or if fewer than N shard files are found, or if the
      shard files were made with different deciders (a timeout or a skip is reported, not a
      failure). --state F appends `left=`, `settled=` and `bad=` lines to F (GITHUB_OUTPUT):
      the queries still undecided over all the runs, those this run decided, and 1 on a failure.
  python3 -I verification/phase4b_cross_full.py . next --left L --settled S --bad B
          --rounds R --timeout T --rerun 0|1 --parts P [--out F]
      Check C6, the chained reruns: whether a run (a rerun if --rerun 1, else a first run of
      --parts parts) whose merge left L queries undecided, settled S of its own and failed
      if B is 1, with R rounds allowed (reruns, this one included if it is one) and a timeout
      of T s, starts the next rerun. Prints the reason; with --out, appends `dispatch=`,
      `timeout=` (next on the ladder 3 600, 7 200, 9 000 s) and `rounds=` lines to F.

One Lean process takes a batch of queries: one `#eval` per query, each appending its answer
to a file as soon as it is computed. The runner watches the file; when one query runs over T
seconds the process is killed, that query is recorded as 'timeout', and the rest of the
batch goes back in the queue. Lean's answer is computed as in C1 (`idcStarA`, then the class
of `line5Pair` by `ctfCheck` on both parts).
"""
import json
import os
import queue
import signal
import subprocess
import sys
import tempfile
import threading
import time
from collections import Counter

ROOT = os.path.abspath(sys.argv[1])
_argv = sys.argv
sys.argv = [_argv[0], ROOT]
sys.path.insert(0, os.path.join(ROOT, 'verification'))
import phase4b_cross as X  # noqa: E402
sys.argv = [_argv[0], os.path.join(ROOT, 'verification')]
import phase4b_b14 as B  # noqa: E402
sys.argv = _argv

HEADERS = {'a': X.LEAN_FILE.split('#eval show IO Unit')[0].replace(
    'import PearlDoCalculus\n', 'import PearlDoCalculus.Ctf.IdcAmended\n')}
HEADERS['m'] = HEADERS['a'].replace(
    'import PearlDoCalculus.Ctf.IdcAmended\n', 'import PearlDoCalculus.Ctf.IdcMerged\n').replace(
    'if idcStarA G U γ δ then', 'if idcStarM G U γ δ then').replace(
    'let p := line5Pair G U γ δ', 'let p := line5PairM G U γ δ').replace(
    'class of `line5Pair`', 'class of `line5PairM`')
assert HEADERS['m'].count('idcStarM') == 1 and 'idcStarA' not in HEADERS['m']
assert HEADERS['m'].count('line5PairM') == 2
DECIDER = ['a']  # set by `shard`
CLASSES = ('YES', 'L1', 'L2', 'residual')
STARTUP = 120  # seconds allowed for a Lean process to load the library
SECS = {}  # seconds per query, as seen by the runner (the first of a batch includes loading)


def lean_file(out, items):
    """One `#eval` per query; each appends `key answer` to `out`."""
    lines = [HEADERS[DECIDER[0]], 'def say (k a : String) : IO Unit :=',
             f'  IO.FS.withFile "{out}" .append fun h => h.putStrLn (k ++ " " ++ a)', '']
    for line in items:
        k, n, es, rk, lat, g, d = line.split('|')
        lines.append(f'#eval say "{k}" (answer ({int(n) - 1} + 1) "{es}" "{rk}" "{lat}" '
                     f'"{g}" "{d}")')
    return '\n'.join(lines) + '\n'


def run_batch(items, timeout, deadline):
    """Run one batch. Returns ({key: answer}, keys to requeue)."""
    keys = [ln.split('|', 1)[0] for ln in items]
    got, secs, t_prev = {}, {}, time.time()
    with tempfile.TemporaryDirectory() as tmp:
        out = os.path.join(tmp, 'out.txt')
        fn = os.path.join(tmp, 'Batch.lean')
        with open(fn, 'w', encoding='utf-8') as fh:
            fh.write(lean_file(out, items))
        # a session of its own, so that a kill reaches `lean` under `lake env` too
        p = subprocess.Popen(['lake', 'env', 'lean', fn], cwd=ROOT, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, text=True, start_new_session=True)
        last, allow, killed = time.time(), timeout + STARTUP, None
        while p.poll() is None:
            time.sleep(0.5)
            n = len(got)
            if os.path.exists(out):
                with open(out, encoding='utf-8') as fh:
                    for ln in fh.read().splitlines():
                        k, a = ln.split(' ', 1)
                        got[k] = a
            if len(got) > n:
                for kk in keys:
                    if kk in got and kk not in secs:
                        secs[kk] = round((time.time() - t_prev) / (len(got) - n), 1)
                last, allow, t_prev = time.time(), timeout, time.time()
            if time.time() - last > allow:
                killed = 'timeout'
            elif time.time() > deadline:
                killed = 'skipped'
            if killed:
                os.killpg(p.pid, signal.SIGKILL)
                break
        log = p.communicate()[0] or ''
        if os.path.exists(out):
            with open(out, encoding='utf-8') as fh:
                for ln in fh.read().splitlines():
                    k, a = ln.split(' ', 1)
                    got[k] = a
    rest = [k for k in keys if k not in got]
    SECS.update(secs)
    if rest and killed == 'timeout':
        got[rest[0]] = 'timeout'
        SECS[rest[0]] = timeout
        rest = rest[1:]
    elif rest and killed is None:
        got[rest[0]] = 'error: ' + log[-1500:].replace('\n', ' | ')
        rest = rest[1:]
    return got, rest


def shard(k, n, out, opt):
    limit = int(opt.get('--limit', 0))
    jobs = int(opt.get('--jobs', os.cpu_count() or 1))
    timeout = float(opt.get('--timeout', 600))
    t0 = time.time()
    deadline = t0 + float(opt.get('--budget', 16200))
    batch = int(opt.get('--batch', 20))
    DECIDER[0] = opt.get('--decider', 'a')
    assert DECIDER[0] in HEADERS, '--decider is a or m'
    rows = X.corpus()
    if '--only' in opt:
        with open(opt['--only'], encoding='utf-8') as fh:
            only = set(fh.read().split())
        rows = [r for r in rows if r[0] in only]
        assert len(rows) == len(only), 'a key of --only is not in the corpus'
        rows.sort(key=lambda r: r[1].n + len(r[1].bi))  # so that each shard gets every size
    rows = [r for i, r in enumerate(rows) if i % n == k]
    rows.sort(key=lambda r: r[1].n + len(r[1].bi))
    total = len(rows)
    if limit:
        rows = rows[:limit]
    info, deciders = {}, {}
    for key, G, g, d in rows:
        D = deciders.setdefault((tuple(G.pa), tuple(G.bi)), X.O.Decider(G))
        port = (B.cls(B.run(D, g, d, True)) if DECIDER[0] == 'm'
                else X.cls(X.run(D, g, d, X.LEAN)))
        info[key] = (G.n + len(G.bi), port, X.lean_line(key, G, g, d))
    print(f'shard {k} of {n}, decider {DECIDER[0]}: {len(rows)} queries, port computed in '
          f'{time.time() - t0:.0f} s; {jobs} Lean processes', flush=True)
    todo = queue.Queue()
    for i in range(0, len(rows), batch):
        todo.put([r[0] for r in rows[i:i + batch]])
    res, lock = {}, threading.Lock()

    def worker():
        while True:
            try:
                keys = todo.get_nowait()
            except queue.Empty:
                return
            if time.time() > deadline:
                got, rest = {kk: 'skipped' for kk in keys}, []
            else:
                got, rest = run_batch([info[kk][2] for kk in keys], timeout, deadline)
            with lock:
                res.update(got)
                if rest:
                    todo.put(rest)
                if len(res) % 100 < len(got):
                    print(f'  {len(res)} done, {time.time() - t0:.0f} s', flush=True)

    threads = [threading.Thread(target=worker) for _ in range(jobs)]
    for t in threads:
        t.start()
    for t in threads:
        t.join()
    with open(out, 'w', encoding='utf-8') as fh:
        fh.write(json.dumps({'meta': {'shard': k, 'of': n, 'queries': total, 'limit': limit,
                                      'timeout': timeout, 'seconds': round(time.time() - t0),
                                      'rerun': '--only' in opt, 'decider': DECIDER[0]}})
                 + '\n')
        for key, _, _, _ in rows:
            size, port, _ = info[key]
            fh.write(json.dumps({'key': key, 'size': size, 'port': port,
                                 'lean': res.get(key, 'skipped'),
                                 'secs': SECS.get(key)}) + '\n')
    st = Counter(outcome(res.get(key, 'skipped'), info[key][1]) for key, *_ in rows)
    print(f'shard {k}: ' + ', '.join(f'{a} {st[a]}' for a in sorted(st)) +
          f'; {time.time() - t0:.0f} s')
    return 0


def outcome(lean, port):
    if lean in ('timeout', 'skipped'):
        return lean
    if lean.startswith('error'):
        return 'error'
    return 'agree' if lean == port else 'DISAGREE'


def load(d):
    """The shard files under `d`, as a list of (meta, records)."""
    out = []
    for dp, _, fs in sorted(os.walk(d)):
        for f in sorted(f for f in fs if f.endswith('.jsonl')):
            with open(os.path.join(dp, f), encoding='utf-8') as fh:
                rs = [json.loads(ln) for ln in fh if ln.strip()]
            out.append((rs[0]['meta'], rs[1:]))
    return out


def undecided(r):
    return r['lean'] in ('timeout', 'skipped')


def combine(files):
    """One record per query. A rerun's answer replaces a timeout or a skip, and must equal
    any other answer; outside reruns no query may appear twice."""
    by = {}
    for meta, recs in sorted(files, key=lambda f: f[0].get('rerun', False)):
        for r in recs:
            old = by.get(r['key'])
            if not meta.get('rerun'):
                assert old is None, f'{r["key"]} appears in two shards (a run given twice?)'
            elif old and not undecided(old):
                assert undecided(r) or r['lean'] == old['lean'], f'{r["key"]}: two answers'
                continue
            by[r['key']] = r
    return list(by.values())


def pending(d, out):
    keys = sorted(r['key'] for r in combine(load(d)) if undecided(r))
    with open(out, 'w', encoding='utf-8') as fh:
        fh.write(''.join(k + '\n' for k in keys))
    print(f'{len(keys)} queries timed out or were skipped')
    return 0 if keys else 1


def merge(d, opt):
    files = load(d)
    prev = load(opt['--previous']) if '--previous' in opt else []
    metas = [m for m, _ in prev + files if not m.get('rerun')]
    decs = sorted(set(m.get('decider', 'a') for m, _ in prev + files))
    name = {'a': 'C3: Lean idcStarA', 'm': 'C5: Lean idcStarM'}.get(''.join(decs), 'C3/C5')
    recs = combine(prev + files)
    expected = sum(m['queries'] for m in metas)
    st = Counter((r['port'], outcome(r['lean'], r['port'])) for r in recs)
    cols = ('agree', 'DISAGREE', 'timeout', 'skipped', 'error')
    rows = [f'| {c} | ' + ' | '.join(str(st[(c, o)]) for o in cols) + ' |' for c in CLASSES]
    tot = '| all | ' + ' | '.join(str(sum(st[(c, o)] for c in CLASSES)) for o in cols) + ' |'
    want = opt.get('--shards')
    ncorp = len(X.corpus())
    sh = sorted(m['shard'] for m in metas)
    of = sorted(set(m['of'] for m in metas))
    slow = sorted((r for r in recs if r.get('secs') is not None), key=lambda r: -r['secs'])
    head = (f'{name} against the port (deciders {decs}), {len(recs)} queries from {len(files)} '
            f'shard files' + (f' (of {want} requested)' if want else '') +
            (f' and {len(prev)} of earlier runs' if prev else '') +
            f': shards {sh} of {of}, which hold {expected} of the corpus\'s {ncorp} queries. '
            f'Lean seconds per query: total {sum(r["secs"] for r in slow):.0f}, largest ' +
            ', '.join(f'{r["key"]} {r["secs"]}' for r in slow[:5]) + '.')
    table = ['| port class | ' + ' | '.join(cols) + ' |', '|---' * (len(cols) + 1) + '|']
    bad = [r for r in recs if outcome(r['lean'], r['port']) in ('DISAGREE', 'error')]
    missing = bool(want) and len(files) < int(want)
    mixed = len(decs) > 1
    tag = name.split(':')[0]
    verdict = f'{tag} OK' if not (bad or missing or mixed) else f'{tag} FAILED'
    if mixed:
        verdict += ' (shard files of different deciders)'
    if missing:
        verdict += f' ({int(want) - len(files)} shard files missing)'
    full = len(recs) == expected and not any(
        outcome(r['lean'], r['port']) in ('timeout', 'skipped') for r in recs)
    verdict += (' (complete' + (', the whole corpus)' if expected == ncorp else ' for these shards)')
                if full else ' (incomplete: see timeouts, skips, shards)')
    again = [r for _, rs in files for r in rs] if prev else []
    if again:
        co = Counter(outcome(r['lean'], r['port']) for r in again)
        head = (f'Rerun of {len(again)} queries at {files[0][0]["timeout"]:.0f} s: ' +
                ', '.join(f'{o} {co[o]}' for o in cols) + '. Not decided: ' +
                (', '.join(f'{r["key"]} ({r["port"]}, {r["size"]} Lean vertices)'
                           for r in recs if undecided(r)) or 'none') + '.\n\n' + head)
    text = '\n'.join([head, ''] + table + rows + [tot, ''] +
                     [f'{outcome(r["lean"], r["port"])}: {r["key"]} ({r["size"]} Lean '
                      f'vertices) port {r["port"]}, Lean {r["lean"][:300]}' for r in bad] +
                     [f'**{verdict}**'])
    print(text)
    if '--summary' in opt:
        with open(opt['--summary'], 'a', encoding='utf-8') as fh:
            fh.write(text + '\n')
    if '--state' in opt:
        left = sum(1 for r in recs if undecided(r))
        settled = sum(1 for _, rs in files for r in rs if not undecided(r))
        with open(opt['--state'], 'a', encoding='utf-8') as fh:
            fh.write(f'left={left}\nsettled={settled}\nbad={int(bool(bad or missing or mixed))}\n')
    return 1 if bad or missing or mixed else 0


LADDER = (3600, 7200, 9000)  # check C6: the timeout of each next rerun, up to the cap


def next_round(left, settled, bad, rounds, timeout, rerun, parts):
    """Check C6: (dispatch, reason, next timeout, rounds for the next run)."""
    t = next((x for x in LADDER if x > timeout), LADDER[-1])
    if bad:
        return False, 'a disagreement, an error or a missing shard: the chain stops', t, 0
    if left == 0:
        return False, 'nothing is left: the chain is complete', t, 0
    if not rerun and parts != 1:
        return False, ('a first run of one part of several starts no chain: start a rerun '
                       'with the ids of every part'), t, 0
    if rerun and settled == 0:
        return False, 'this round settled nothing new: the chain stops', t, 0
    nxt = rounds - 1 if rerun else rounds
    if nxt < 1:
        return False, f'{left} queries are left, but no round is left: the chain stops', t, 0
    return True, f'{left} queries are left: the next rerun runs them at {t} s', t, nxt


def chain_next(opt):
    go, why, t, r = next_round(int(opt['--left']), int(opt['--settled']), opt['--bad'] == '1',
                               int(opt['--rounds']), float(opt['--timeout']),
                               opt['--rerun'] == '1', int(opt['--parts']))
    print(why)
    if '--out' in opt:
        with open(opt['--out'], 'a', encoding='utf-8') as fh:
            fh.write(f'dispatch={str(go).lower()}\ntimeout={t}\nrounds={r}\nreason={why}\n')
    return 0


def main():
    args = sys.argv[2:]
    opt = {a: args[i + 1] for i, a in enumerate(args) if a.startswith('--')}
    if args[0] == 'shard':
        return shard(int(args[1]), int(args[2]), args[3], opt)
    if args[0] == 'pending':
        return pending(args[1], args[2])
    if args[0] == 'merge':
        return merge(args[1], opt)
    if args[0] == 'next':
        return chain_next(opt)
    print(__doc__)
    return 2


if __name__ == '__main__':
    sys.exit(main())
