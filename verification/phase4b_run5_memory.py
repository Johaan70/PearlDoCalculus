r"""Phase 4b, B10 (docs/design-phase4b.md, section "B10", "Run #5"): the 8 queries that ran out of
memory (2 500 MiB a worker) in run #5 of four-vertices.yml, decided one at a time, and query 9,
the one query out of memory in run #6 that run #5 did not have ("Run #6").

Usage:
  python3 -I verification/phase4b_run5_memory.py verification [--noise MB] [--only N]

For each query: idcStarM's answer (phase4b_b14) and idcStarA's (the oracle's `decide`), the
case of the line-5 pair (phase4b_r_cases), both B11 tests with idcStarM, and D12's witness search
(phase4b_oracle.find_witness) on the line-5 pair. A witness found there is verified exactly
(the same P*, positive observed law, delta possible in both, different conditionals), so the
query is not identifiable. With --noise MB, each query's correlated-noise step
(phase4b_four.noise_kind, where run #5's search spent its memory) is also run in a child process
capped at MB MiB, and whether it ran out is reported. Output: phase4b_run5_memory_output.txt,
or with --only N (query N alone) phase4b_memory_queryN_output.txt.
"""
import multiprocessing
import os
import random
import resource
import sys
import time

sys.path.insert(0, os.path.abspath(sys.argv[1]))
import phase4b_four as F  # noqa: E402
import phase4b_b14 as M  # noqa: E402

O, RC = F.O, F.RC

QUERIES = [  # (pa, bi, gamma, delta), as run #5's summary lists them
    ([[], [0], [1], [0, 1, 2]], [[0, 2], [0, 3], [1, 3]], [(2, ((1, 0),), 0)],
     [(2, ((1, 1),), 1), (3, (), 0), (3, ((0, 0),), 1), (3, ((0, 1), (1, 0)), 0)]),
    ([[], [0], [1], [0, 1, 2]], [[0, 1], [1, 3], [2, 3]], [(2, ((1, 0),), 0)],
     [(2, (), 0), (3, ((0, 0), (1, 0)), 0), (3, ((0, 1),), 1), (3, ((0, 1), (1, 1)), 1)]),
    ([[], [0], [1], [0, 1, 2]], [[0, 2], [1, 3], [2, 3]], [(2, ((1, 1),), 0)],
     [(2, ((0, 0),), 1), (3, (), 0), (3, ((0, 1), (1, 1)), 0), (3, ((0, 1), (2, 1)), 1)]),
    ([[], [0], [1], [0, 1, 2]], [[0, 1], [0, 2], [2, 3]], [(2, ((0, 1),), 0)],
     [(2, ((0, 0),), 0), (3, ((0, 0), (1, 1)), 0), (3, ((0, 1),), 0), (3, ((2, 1),), 1)]),
    ([[], [0], [0], [0, 1, 2]], [[0, 3], [1, 2], [1, 3]], [(2, ((0, 1),), 0)],
     [(2, (), 0), (3, ((0, 0), (1, 0)), 0), (3, ((0, 0), (2, 0)), 1), (3, ((0, 1), (1, 0)), 1)]),
    ([[], [0], [0, 1], [0, 1, 2]], [[0, 1], [0, 3], [2, 3]], [(2, ((0, 1), (1, 1)), 0)],
     [(2, ((0, 0), (1, 0)), 0), (3, (), 1), (3, ((0, 1), (1, 1)), 1), (3, ((1, 0),), 0)]),
    ([[], [0], [0, 1], [0, 1, 2]], [[0, 3], [1, 2], [1, 3]], [(2, ((0, 1), (1, 1)), 0)],
     [(2, ((0, 0), (1, 0)), 1), (3, ((0, 1),), 0), (3, ((0, 1), (1, 1)), 0), (3, ((1, 0),), 1)]),
    ([[], [], [0, 1], [0, 2]], [[0, 3], [1, 2], [2, 3]], [(2, ((0, 0), (1, 0)), 0)],
     [(3, ((0, 0), (1, 0)), 0), (3, ((0, 0), (1, 1)), 1), (3, ((0, 1), (1, 1)), 1),
      (3, ((1, 0),), 0)]),
    # query 9: run #6 (decider m), as its summary lists it
    ([[], [0], [1], [0, 1, 2]], [[0, 3], [1, 2], [2, 3]], [(2, ((0, 0),), 1)],
     [(2, (), 1), (3, ((0, 0),), 1), (3, ((0, 0), (1, 1)), 1), (3, ((0, 1), (2, 0)), 0)]),
]


def decider(pa, bi):
    return O.Decider(F.P.ADMG(len(pa), [list(p) for p in pa], [tuple(b) for b in bi]))


def noise_child(i, mb, out):
    resource.setrlimit(resource.RLIMIT_AS, (mb << 20, mb << 20))
    F.DECIDER = 'm'
    pa, bi, g, d = QUERIES[i]
    D = decider(pa, bi)
    pair = F.decide(D, g, d)[2]
    t, kind, ran_out = time.time(), None, False
    try:
        kind = F.noise_kind(D, *pair)
    except MemoryError:  # report after the except block, once the search's frames are freed
        ran_out = True
    D.memo.clear()
    F.forget()
    out.put(f'noise step: OUT OF MEMORY at {mb} MiB after {time.time() - t:.0f} s' if ran_out
            else f'noise step: {kind}, {time.time() - t:.0f} s')


def main():
    args = sys.argv[2:]
    noise = int(args[args.index('--noise') + 1]) if '--noise' in args else 0
    only = int(args[args.index('--only') + 1]) if '--only' in args else 0
    chosen = [only - 1] if only else range(len(QUERIES))
    F.DECIDER = 'm'
    lines, decided = [], 0
    for i in chosen:
        pa, bi, g, d = QUERIES[i]
        start = len(lines)
        D = decider(pa, bi)
        m, a = M.decide_m(D, g, d), D.decide(g, d)
        lines.append(f'query {i + 1}: pa {pa} bi {bi} gamma {g} delta {d}')
        lines.append(f'  idcStarM: {m[0]} {m[1]}; M changed nothing: {not any(M.M_CHANGED)}; '
                     f'idcStarA: {a[0]} {a[1]}; the line-5 pair is the query: {m[2] == (g, d)}')
        pair = m[2]
        if m[1] == 'residual':
            lines.append(f'  case: {RC.case_of(D, *pair)[0]}; B11: {F.b11(D, g, d)}; '
                         f'B11 with gamma: {F.b11_gamma(D, g, d)}')
            t = time.time()
            w = O.find_witness(D, *pair, tuple(pair),
                               random.Random(repr((D.G.pa, D.G.bi, *pair))))
            lines.append(f'  witness: {w}, {time.time() - t:.0f} s')
            decided += bool(w)
        if noise:
            q = multiprocessing.Queue()
            p = multiprocessing.Process(target=noise_child, args=(i, noise, q))
            p.start()
            p.join()
            lines.append('  ' + (q.get() if not q.empty() else f'noise step: exit {p.exitcode}'))
        print('\n'.join(lines[start:]), flush=True)
    last = f'memory queries: {decided} of {len(chosen)} not identifiable (verified witness)'
    print(last)
    name = f'phase4b_memory_query{only}_output.txt' if only else 'phase4b_run5_memory_output.txt'
    with open(os.path.join(os.path.abspath(sys.argv[1]), name), 'w', encoding='utf-8') as fh:
        fh.write('\n'.join(lines + [last]) + '\n')
    return 0 if decided == len(chosen) else 1


if __name__ == '__main__':
    sys.exit(main())
