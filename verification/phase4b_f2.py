r"""Phase 4b, unit F2 (docs/design-phase4b.md, section F1.6): what round 1 of five-vertices.yml
(GitHub run 50850036332) left undone, named and run again on this server.

Round 1's merge failed on two things only: stratum E had 828 of its 840 units (all 12 missing ones
in shard 7: 9 never started before the budget ran out, 3 started and given up 40 minutes after
it), and 9 items ran out of memory at the cap of 2 500 MiB (5 whole B14 tasks, 4 single B14
queries). Shard 7's file does not say which 3 units were given up; stage 2 of `rerun` finds them.

Usage:
  python3 -I verification/phase4b_f2.py verification rerun OUT [--mem-mb M]
      One process, three stages, each item in a fresh worker (start method forkserver, one at a
      time), one JSON line per item appended to OUT; items already in OUT are skipped, so it can
      be started again after a stop.
      1. The 9 memory items (OOM_QUERIES, OOM_TASKS) with round 1's search (phase4b_five.run,
         decider m), each worker with an address space of M MiB (default 3000).
      2. 'count': for each of the first 33 units of shard 7 (the ones that started), the counts
         that do not need the separation search: queries, residual, case D (`classify` and the
         B11 tests replaced by a stub; they do not change these counts). Then the triples of
         units with no row in the shard's list whose counts, taken away from the 33's, give
         shard 7's own (SHARD7): the given-up units.
      3. The 9 units that never started (NOT_STARTED), then the given-up ones: the triple if
         stage 2 finds one, else every unit in any triple it finds; with round 1's search.
  python3 -I verification/phase4b_f2.py verification report OUT
      Sums up OUT in the form of five-vertices.yml's report (stages 1 and 3) and gives stage 2's
      answer; exit 1 on an R suspect that neither B11 test explains, a clash or an error.
"""
import ast
import itertools
import json
import multiprocessing
import os
import resource
import sys
import time
from collections import Counter

sys.path.insert(0, os.path.abspath(sys.argv[1]))
import phase4b_five as F  # noqa: E402

RUN = 50850036332
# Shard 7 of round 1, from its file in the run's report artifact: 42 units of E (every 20th from
# the 8th), 30 done, 3 given up, and these counts over the 30 done ones.
SHARD7 = {'queries': 260914, 'residual': 137823, 'case D': 18098, 'done': 30, 'given up': 3}
STARTED = 33  # tasks start in order; the shard started 30 + 3 of its units before the budget ended
# Units of shard 7 with a row in its list (a query that only correlated noise separates): these
# finished. Positions in the shard's own order (e_units()[7::20]).
LISTED = [2, 3, 10, 12, 13, 16, 18, 21, 22, 24, 28]
# The 4 queries and the 5 tasks that ran out of memory, as the shard files list them.
OOM_QUERIES = [
    (10, [[], [], [0, 1], [0, 1, 2], [0, 1, 2, 3]], [[0, 1], [0, 2], [0, 4], [1, 2], [2, 4]],
     "[(1, (), 0)]",
     "[(4, ((1, 0), (2, 0)), 0), (4, ((1, 0), (2, 1)), 1), (4, ((1, 1), (2, 0)), 0), (4, ((3, 0),), 1)]"),
    (6, [[], [0], [0, 1], [0, 1, 2], [0, 2, 3]],
     [[0, 1], [0, 2], [0, 3], [0, 4], [1, 2], [2, 4], [3, 4]],
     "[(0, (), 0)]",
     "[(4, ((0, 0),), 0), (4, ((0, 1),), 0), (4, ((0, 1), (1, 0)), 0), (4, ((1, 0),), 0)]"),
    (8, [[], [0], [0, 1], [0, 1], [1, 2, 3]],
     [[0, 1], [0, 2], [0, 3], [0, 4], [1, 2], [1, 3], [2, 3], [2, 4]],
     "[(1, ((0, 0),), 0)]",
     "[(4, (), 0), (4, ((0, 0), (2, 0)), 1), (4, ((1, 0), (2, 1)), 0), (4, ((1, 1),), 0)]"),
    (8, [[], [0], [0, 1], [0, 1, 2], [1, 2, 3]], [[0, 4], [1, 4], [2, 4], [3, 4]],
     "[(1, ((0, 0),), 0)]",
     "[(4, ((0, 0),), 0), (4, ((1, 0),), 1), (4, ((1, 0), (2, 0)), 1), (4, ((1, 1),), 0)]"),
]
OOM_TASKS = ['F1|1|B14|1|20', 'F1|1|B14|5|1', 'F1|1|B14|6|20', 'F1|1|B14|8|4', 'F1|1|B14|11|6']
# Shard 7's units that never started: positions 33 to 41 (tasks start in order).
NOT_STARTED = list(range(STARTED, 42))


def shard7():
    return F.e_units()[7::20]


def ident_unit(pos):
    """Queries, residual and case D of shard 7's unit `pos`, without the separation search."""
    B = F.B
    B.classify = lambda D, g, d, st, notes: 'rescue 1'  # a separating kind: nothing is listed
    B.b11 = B.b11_gamma = lambda D, g, d, cap=64: None
    t0 = time.time()
    st, _ = F.e_task(shard7()[pos])
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss >> 10
    return {'kind': 'count', 'item': f'count shard 7 unit {pos}', 'pos': pos,
            'queries': st['E queries'], 'residual': st['E residual'], 'case D': st['E case D'],
            'seconds': round(time.time() - t0, 1), 'peak MiB': peak}


def given_up(counts):
    """Stage 2's answer: the triples of unlisted started units that account for the difference
    between the 33 started units' counts and shard 7's."""
    keys = ('queries', 'residual', 'case D')
    tot = {k: sum(counts[p][k] for p in range(STARTED)) for k in keys}
    want = {k: tot[k] - SHARD7[k] for k in keys}
    free = [p for p in range(STARTED) if p not in LISTED]
    sols = [c for c in itertools.combinations(free, SHARD7['given up'])
            if all(sum(counts[p][k] for p in c) == want[k] for k in keys)]
    return tot, want, sols


def unit_item(pos):
    u = shard7()[pos]
    ev = F.B.events(F.B.P.ADMG(F.N_V, [list(p) for p in F.pa_of(F.CHAIN)], list(u[0])))
    return ('unit', f'shard 7 unit {pos} (E unit {F.e_units().index(u)}): chain, bi '
            f'{[list(e) for e in u[0]]}, first event of gamma {ev[u[1]]}', u)


def memory_items():
    out = [('query', f'shard {s}: pa {pa} bi {bi} gamma {g} delta {d}', (pa, bi, g, d))
           for s, pa, bi, g, d in OOM_QUERIES]
    return out + [('task', seed, seed) for seed in OOM_TASKS]


def run_item(item):
    kind, name, arg = item
    t0 = time.time()
    if kind == 'query':
        pa, bi, g, d = arg
        st, bad = Counter(), []
        try:
            D = F.B.O.Decider(F.B.P.ADMG(F.N_V, pa, bi))
            F.one_query(D, ast.literal_eval(g), ast.literal_eval(d), 'B14', st, bad,
                        sum(len(p) for p in pa))
            st['tasks run with decider m'] += 1
        except MemoryError:
            F.B.forget()
            st['tasks out of memory'] += 1
            bad.append(['memory', None, pa, bi, g, d, ''])
    else:
        st, bad = F.run(('E', arg) if kind == 'unit' else ('B14', arg))
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss >> 10
    return {'kind': kind, 'item': name, 'seconds': round(time.time() - t0, 1), 'peak MiB': peak,
            'stats': dict(st), 'list': bad}


def load(out):
    rows = []
    if os.path.exists(out):
        with open(out, encoding='utf-8') as fh:
            rows = [json.loads(line) for line in fh]
    return rows


def rerun(out, opt):
    mem = int(opt.get('--mem-mb', 3000))
    F.setup(0, 'm')
    ctx = multiprocessing.get_context('forkserver')

    def go(fn, it, cap):
        if it[1] in {x['item'] for x in load(out)}:
            return
        with ctx.Pool(1, F.setup, (cap, 'm'), maxtasksperchild=1) as pool:
            x = pool.apply(fn, (it,) if fn is run_item else (it[2],))
        x['mem mb'] = cap
        with open(out, 'a', encoding='utf-8') as fh:
            fh.write(json.dumps(x) + '\n')
        print(time.strftime('%Y-%m-%d %H:%M:%S'), x['item'], x['seconds'], 's,', x['peak MiB'],
              'MiB', {k: v for k, v in x.get('stats', {}).items() if 'memory' in k or 'error' in k},
              flush=True)

    print(f'run {RUN}, F2 rerun: address space {mem} MiB a worker', flush=True)
    for it in memory_items():  # stage 1
        go(run_item, it, mem)
    for pos in range(STARTED):  # stage 2
        go(ident_unit, ('count', f'count shard 7 unit {pos}', pos), 0)
    counts = {x['pos']: x for x in load(out) if x['kind'] == 'count'}
    tot, want, sols = given_up(counts)
    print(f'stage 2: the given-up units account for {want}; triples: {sols}', flush=True)
    for pos in NOT_STARTED + sorted({p for c in sols for p in c}):  # stage 3
        go(run_item, unit_item(pos), mem)
    print('all stages done', flush=True)
    return 0


def report(out, opt):
    F.setup(0, 'm')  # the sampling table, which unit_item needs to name the given-up units
    rows = load(out)
    st, bad, n = Counter(), [], Counter()
    counts = {x['pos']: x for x in rows if x['kind'] == 'count'}
    for x in rows:
        n[x['kind']] += 1
        if x['kind'] == 'count':
            continue
        F.add(st, Counter(x['stats']))
        bad += x['list']
        print(f"{x['kind']}: {x['item']}: {x['seconds']} s, peak {x['peak MiB']} MiB")
    print(f'items: {dict(n)}')
    if len(counts) == STARTED:
        tot, want, sols = given_up(counts)
        print(f'stage 2: the 33 started units: {tot}; shard 7: {SHARD7}; the given-up units '
              f'account for {want}; triples that do: {len(sols)}')
        for c in sols:
            print('  ', [unit_item(p)[1] for p in c])
    else:
        print(f'stage 2: {len(counts)} of {STARTED} units counted')
    print(F.report(st, bad))
    return 1 if any(b[0] in ('R', 'clash', 'error') for b in bad) else 0


def main():
    args = sys.argv[2:]
    opt = {a: args[i + 1] for i, a in enumerate(args) if a.startswith('--')}
    cmd = {'rerun': rerun, 'report': report}.get(args[0] if args else '')
    if cmd is None:
        raise SystemExit(__doc__)
    return cmd(args[1], opt)


if __name__ == '__main__':
    sys.exit(main())
