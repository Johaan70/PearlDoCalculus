r"""Phase 4b, unit B10 (docs/design-phase4b.md, section "B10"): a search for a counterexample to
conjectures R and R' on graphs with four observed vertices, in shards on GitHub Actions
(.github/workflows/four-vertices.yml, started by hand only).

Usage:
  python3 -I verification/phase4b_four.py verification shard K N OUT [--budget S] [--jobs J]
          [--units L] [--full 0]
      Shard K of N. Part A: its share of the full corpus; then, until S seconds are used up
      (default 14400), part B: samples. --units L: only the first L units of part A (a
      test). --full 0: no part A. --jobs J: processes (default: the number of CPUs).
  python3 -I verification/phase4b_four.py verification merge DIR [--shards N] [--summary F]
      Adds up the shards' results and lists the suspects. Exit 1 if there is an R suspect, an
      error, or fewer than N shard files.
  python3 -I verification/phase4b_four.py verification query PA BI GAMMA DELTA
      One query, as a suspect is printed: what the search finds for its line-5 pair.

Part A: every ADMG with four observed vertices, up to renaming (1 567), and on it every query of
two or three events, gamma and delta nonempty, at most two subscript vertices per event, labels
in {0, 1}, up to swapping the two labels at a vertex. A unit is a graph and a first event of
gamma. Part B: random queries of four or five events. Three in four are `linked`: a path of two
or three bidirected edges a - b - c (- d) whose nonadjacent vertices share no latent; gamma is
one event at a descendant of a, and delta has an event at a descendant of each inner vertex
(so that the path can be open given delta) and one or two at descendants of the last.

For each query: `decide` (phase4b_oracle, idcStarA's port). Only the residual queries in case D
matter: the others are decided by theorems (case J by lemma J). For case D, in this order,
on the line-5 pair, until something separates:
  rescue 1, rescue 2   a joint rescue (lemma B8.4) at one vertex, or at two vertices that
                       share a latent (phase4b_dopen.find_rescue);
  noise                the chain models with independent generic noise: Delta != 0;
  correlated           the same with noise correlated through latents of G (lemma B8.2);
  W1, W1+, W3, W4      D12's witness search (phase4b_oracle.find_witness).
The first three lines are the chain models, so a query that only the last one separates is a
suspect for R' ("R'"); one that nothing separates is a suspect for R ("R"). A suspect is not
a counterexample: the search is random. All arithmetic is exact, so whatever separates is a
proof for that query, by lemmas B8.2 and B8.4 (their P* agreement is not recomputed here).
Fact (a) of B7.2 is checked on every chain that is tried; where it fails, the query is listed
("fact (a)").
"""
import itertools
import json
import multiprocessing
import os
import random
import sys
import time
import traceback
from ast import literal_eval
from collections import Counter

sys.path.insert(0, os.path.abspath(sys.argv[1]))
import phase4b_dopen as N  # noqa: E402

O, RC = N.O, N.RC
P, n = O.P, 4
PAIRS = list(itertools.combinations(range(n), 2))


def graphs():
    """One (pa, bi) per class of ADMGs on four vertices, up to renaming."""
    out = set()
    subs = [[e for i, e in enumerate(PAIRS) if m >> i & 1] for m in range(64)]
    perms = list(itertools.permutations(range(n)))
    for de in subs:
        ok = [p for p in perms if all(p[a] < p[b] for a, b in de)]
        for be in subs:
            out.add(min((tuple(sorted((p[a], p[b]) for a, b in de)),
                         tuple(sorted(tuple(sorted((p[a], p[b]))) for a, b in be)))
                        for p in ok))
    return [(tuple(tuple(a for a, b in de if b == v) for v in range(n)), list(be))
            for de, be in sorted(out)]


def events(G):
    evs = set()
    for v in range(n):
        others = [u for u in range(n) if u != v]
        for k in range(3):
            for X in itertools.combinations(others, k):
                for xs in itertools.product((0, 1), repeat=k):
                    for x in (0, 1):
                        evs.add((v, P.minimize(G, v, tuple(zip(X, xs))), x))
    return sorted(evs)


def flip(q, f):
    return sorted((v, tuple((u, y ^ f[u]) for u, y in s), x ^ f[v]) for v, s, x in q)


def least(g, d):
    """Is (g, d) the least of its versions under swapping the labels at vertices?"""
    return all((flip(g, f), flip(d, f)) >= (g, d)
               for f in itertools.product((0, 1), repeat=n) if any(f))


def zero(e):
    return e[2] == 0 and all(y == 0 for _, y in e[1])


# ------------------------------------------------------------------ one query


def relevant(G, q):
    """The bidirected edges with both ends among the ancestors of the query's vertices."""
    need = set(v for v, _, _ in q)
    for v in reversed(range(n)):
        if v in need:
            need |= set(G.pa[v])
    return [e for e in G.bi if set(e) <= need]


def noise_kind(D, g, d):
    """'noise' or 'correlated' if generic noise separates some chain pair, else None."""
    edges = relevant(D.G, g + d)
    tries = [('noise', 'laws', (), 1, 9)] + [('correlated', m, E, c, s) for m, E, c, s in
                                             [('laws', tuple(edges), 1, 9),
                                              ('laws', tuple(edges), 2, 99),
                                              ('args', tuple(edges), 2, 99)] if E]
    for kind, mode, E, comps, size in tries:
        for A, B, _ in N.chains(D, g, d):
            if N.separates(*[N.noisy(M, mode, size, E, comps, size) for M in (A, B)], g, d):
                return kind
    return None


def classify(D, g, d, st, notes):
    """What separates the case-D pair (g, d)."""
    best = None
    for A, B, _ in N.chains(D, g, d):
        try:
            r = N.find_rescue(A, B, g, d)
        except AssertionError as e:
            st['chains where fact (a) fails'] += 1
            notes.append(str(e))
            continue
        if r and (best is None or len(r[0]) < len(best[0])):
            best = r
        if best and len(best[0]) == 1:
            break
    if best:
        return f'rescue {len(best[0])}'
    kind = noise_kind(D, g, d)
    if kind:
        return kind
    w = O.find_witness(D, g, d, (g, d), random.Random(repr((D.G.pa, D.G.bi, g, d))))
    return w[0] if w else None


def query(D, g, d, part, st, bad):
    st[part + ' queries'] += 1
    _, how, pair, _ = D.decide(g, d)
    if how != 'residual':
        return
    st[part + ' residual'] += 1
    case, chains, facts = RC.case_of(D, *pair)
    st['Lean facts fail on some chain'] += not facts
    if case != 'D':
        return
    st[part + ' case D'] += 1
    st[part + ' case D, no chain built'] += chains == 0
    notes, t0 = [], time.time()
    kind = classify(D, *pair, st, notes)
    st[f'{part} case D: {kind}'] += 1
    st['seconds on case D'] += round(time.time() - t0, 3)
    if kind not in ('rescue 1', 'rescue 2', 'noise'):
        tag = 'R' if kind is None else 'correlated' if kind == 'correlated' else "R'"
        bad.append([tag, kind, [list(x) for x in D.G.pa], D.G.bi, repr(g), repr(d), repr(pair)])
    if notes:
        bad.append(['fact (a)', kind, [list(x) for x in D.G.pa], D.G.bi, repr(g), repr(d),
                    repr(pair) + ' ' + notes[0]])


# ------------------------------------------------------------------ the two parts


def part_a(unit):
    (pa, bi), i = unit
    D = O.Decider(P.ADMG(n, [list(p) for p in pa], bi))
    ev, st, bad = events(D.G), Counter(), []
    e = ev[i]
    rest = [x for x in ev if x != e]
    qs = ((([e], list(d)) for k in (1, 2) for d in itertools.combinations(rest, k)),
          (([e, f], [x]) for f in ev[i + 1:] for x in rest if x != f))
    for g, d in itertools.chain(*qs):
        if least(g, d):
            query(D, g, d, 'A', st, bad)
    st['units of part A'] += 1
    return st, bad


def linked_paths(G):
    """Paths of 2 or 3 bidirected edges with no other edge between their vertices."""
    has = [[(min(a, b), max(a, b)) in G.bi for b in range(n)] for a in range(n)]
    return [p for k in (3, 4) for p in itertools.permutations(range(n), k)
            if all(has[p[i]][p[j]] == (j == i + 1) for i in range(k) for j in range(i + 1, k))]


def part_b(arg):
    seed, count, GS = arg
    rng, st, bad = random.Random(f'B10|{seed}'), Counter(), []
    while count:
        pa, bi = rng.choice(GS)
        D = N.decider(pa, bi)
        ev, paths = events(D.G), linked_paths(D.G)
        for _ in range(min(20, count)):
            count -= 1
            if rng.random() < 0.75 and paths:
                p = rng.choice(paths)

                def at(v):
                    below = {v}
                    for w in range(n):
                        if below & set(D.G.pa[w]):
                            below.add(w)
                    return rng.choice([e for e in ev if e[0] in below])
                g = [at(p[0])]
                d = [at(v) for v in p[1:-1]] + [at(p[-1]) for _ in range(rng.choice((1, 2, 2)))]
                part = 'B linked'
            else:
                k = rng.choice((1, 1, 2))
                g, d = rng.sample(ev, k), rng.sample(ev, 4 - k)
                part = 'B other'
            query(D, sorted(set(g)), sorted(set(d)), part, st, bad)
    return st, bad


def run(task):
    part, arg = task
    try:
        return (part_a if part == 'A' else part_b)(arg)
    except Exception:  # an error is reported, and the search goes on
        return Counter({'errors': 1}), [['error', None, None, None, '', '', repr(arg)[:300] + ' ' +
                                         traceback.format_exc()[-1500:]]]


def shard(k, N_, out, opt):
    t0, GS = time.time(), graphs()
    deadline = t0 + float(opt.get('--budget', 14400))
    units = []
    if opt.get('--full', '1') != '0':
        for pa, bi in GS:
            ev = events(P.ADMG(n, [list(p) for p in pa], bi))
            units += [((pa, bi), i) for i, e in enumerate(ev) if zero(e)]
    mine = units[k::N_]
    random.Random(k).shuffle(mine)  # so that a cut at the deadline takes no class of graphs
    if '--units' in opt:
        mine = mine[:int(opt['--units'])]
    st, bad = Counter(), []

    def tasks():
        for u in mine:
            yield 'A', u
        for j in itertools.count():
            yield 'B', (f'{k}|{j}', 400, GS)

    jobs = int(opt.get('--jobs', os.cpu_count() or 1))
    todo, live = tasks(), set()
    with multiprocessing.Pool(jobs) as pool:
        while time.time() < deadline or live:
            while len(live) < jobs + 2 and time.time() < deadline:
                live.add(pool.apply_async(run, (next(todo),)))
            done = {r for r in live if r.ready()}
            live -= done
            for r in done:
                s, b = r.get()
                st.update(s)
                bad += b
            if not done:
                time.sleep(0.2)
            if time.time() > deadline + 2400:  # a task that does not end is given up
                st['tasks given up'] += len(live)
                break
    with open(out, 'w', encoding='utf-8') as fh:
        json.dump({'shard': k, 'of': N_, 'units': len(mine), 'seconds': round(time.time() - t0),
                   'stats': st, 'list': bad}, fh)
    report([st], bad, len(mine))
    return 0


def report(stats, bad, units):
    st = sum(stats, Counter())
    lines = [f'part A: {st["units of part A"]} of {units} units done', '']
    lines += [f'{a}: {round(st[a])}' for a in sorted(st)] + ['']
    for tag, what in (('R', 'R SUSPECTS: nothing separates'),
                      ("R'", "R' suspects: only D12's generators separate"),
                      ('fact (a)', 'fact (a) of B7.2 fails on some chain'), ('error', 'ERRORS'),
                      ('correlated', 'only correlated noise separates')):
        rows = sorted((b for b in bad if b[0] == tag), key=lambda b: len(str(b)))
        lines.append(f'{what}: {len(rows)}')
        for _, kind, pa, bi, g, d, pair in rows[:200 if tag in ('R', "R'") else 5]:
            lines.append(f'  {kind}: pa {pa} bi {bi} gamma {g} delta {d} line-5 pair {pair}')
    text = '\n'.join(lines)
    print(text, flush=True)
    return text


def merge(d, opt):
    data = []
    for f in sorted(f for f in os.listdir(d) if f.endswith('.json')):
        with open(os.path.join(d, f), encoding='utf-8') as fh:
            data.append(json.load(fh))
    bad = [b for x in data for b in x['list']]
    text = report([Counter(x['stats']) for x in data], bad, sum(x['units'] for x in data))
    missing = int(opt.get('--shards', 0)) - len(data)
    fail = missing > 0 or any(b[0] in ('R', 'error') for b in bad)
    last = f'B10: {len(data)} shards' + (f', {missing} MISSING' if missing > 0 else '') + \
        (': LOOK AT THE SUSPECTS AND ERRORS' if fail else ': no R suspect')
    print(last)
    if '--summary' in opt:
        with open(opt['--summary'], 'a', encoding='utf-8') as fh:
            fh.write(f'**{last}**\n\n```\n{text}\n```\n')
    return 1 if fail else 0


def main():
    args = sys.argv[2:]
    opt = {a: args[i + 1] for i, a in enumerate(args) if a.startswith('--')}
    if args[0] == 'shard':
        return shard(int(args[1]), int(args[2]), args[3], opt)
    if args[0] == 'merge':
        return merge(args[1], opt)
    pa, bi, g, d = map(literal_eval, args[1:5])
    D, st = O.Decider(P.ADMG(len(pa), [list(p) for p in pa], bi)), Counter()
    v, how, pair, _ = D.decide(g, d)
    print(v, how, pair, RC.case_of(D, *pair) if how == 'residual' else '')
    if how == 'residual':
        print('separated by:', classify(D, *pair, st, []), dict(st))
    return 0


if __name__ == '__main__':
    sys.exit(main())
