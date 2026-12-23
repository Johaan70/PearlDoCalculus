r"""Phase 4b, unit G1 (docs/design-b9.md, section 13): the R' suspects of the five-vertex search.

An R' suspect is a residual NO query in case D that rounds 1 to 3 of five-vertices.yml separated
only by D12's generator W1: no joint rescue (lemma B8.4, at one vertex or at both ends of one
bidirected edge), no independent and no correlated noise on the chain models.

Usage:
  python3 -I verification/phase4b_g1.py verification collect OUT DIR1 DIR2 DIR3
      The R' rows of the shard files under DIR1..3 (the report artifacts of rounds 1, 2, 3),
      one JSON line each, sorted, into OUT (verification/phase4b_g1_rprime.jsonl).
  python3 -I verification/phase4b_g1.py verification check IN OUT [--until S]
      For each row of IN, W1 again, exactly as the search ran it (phase4b_oracle.find_witness's
      first loop, with the search's seed repr((pa, bi, gamma', delta'))), and the first W1
      pair that D12's verify_pair accepts; then the same pair checked a second time by this
      file's own evaluation (`cf_prob`, `pstar`): the same P*, positive observed laws, delta'
      possible in both, different conditionals. Then the analysis of section 13 (`analyse`).
      One JSON line per row, appended to OUT; rows already there are skipped; no new row
      starts after S seconds (default 540).
  python3 -I verification/phase4b_g1.py verification cross IN OUT --ids I,J,...
      D12's own verify_pair on the same W1 pair, for the rows given: it must agree with the
      second check (verdict and both conditionals).
  python3 -I verification/phase4b_g1.py verification noise IN OUT --ids I,J,... [--delta 1]
      The chain models with generic noise correlated through every latent among the query's
      ancestors (phase4b_dopen.noisy, mode 'laws', two components), with weights up to 10^6
      instead of the search's 9 and 99, on every chain of the joint (and of delta' with
      --delta 1): does Delta vanish at the random point?
  python3 -I verification/phase4b_g1.py verification rescue IN OUT --ids I,J,...
      What every joint rescue of the search's shapes does on every chain of the joint.
  python3 -I verification/phase4b_g1.py verification four-sample OUT [--k K]
      A seeded uniform sample of the four-vertex D-open queries that B9.6 recorded.
  python3 -I verification/phase4b_g1.py verification c1 IN OUT [--tries T]
      Candidate C1 (recoupling at one vertex) on each row of IN, with up to T base models
      (default 1).
  python3 -I verification/phase4b_g1.py verification implication IN OUT
      For each row: with value sets {0, 1}, and with {0, 1, 2}, does delta' force gamma'
      (`implication`, exact, on a model in which every vertex answers freely)?
  python3 -I verification/phase4b_g1.py verification report RPRIME CHECK - - FOUR C1 CROSS IMPL RESCUE
      Sums everything up (the recorded output is phase4b_g1_output.txt).
All arithmetic is exact (fractions). No Lean.
"""
import ast
import glob
import itertools
import json
import os
import random
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as F

sys.path.insert(0, os.path.abspath(sys.argv[1]))
import phase4b_oracle as O  # noqa: E402
import phase4b_dopen as N  # noqa: E402

PAIRS = (('orig', 'indep'), ('orig', 'quant'), ('indep', 'quant'))


# ------------------------------------------------------------------ collect


def stratum(pa, g, d):
    """B14 is the only stratum of form (1, 4); a (1, 3) query is T13 on a graph with a directed
    path through all five vertices (a total order), else O13."""
    if (len(g), len(d)) == (1, 4):
        return 'B14'
    total = all(i - 1 in pa[i] for i in range(1, len(pa)))
    return 'T13' if total else 'O13'


def collect(out, dirs):
    rows = []
    for r, dr in enumerate(dirs, 1):
        for f in sorted(glob.glob(os.path.join(dr, 'shards', 'shard-*.json'))):
            with open(f, encoding='utf-8') as fh:
                x = json.load(fh)
            assert x['round'] == str(r), (f, x['round'])
            for b in x['list']:
                if b[0] == "R'":
                    g, d = ast.literal_eval(b[4]), ast.literal_eval(b[5])
                    rows.append({'round': r, 'shard': x['shard'], 'stratum': stratum(b[2], g, d),
                                 'separated by': b[1], 'pa': b[2], 'bi': b[3], 'gamma': b[4],
                                 'delta': b[5], 'line-5 pair': b[6]})
    rows.sort(key=lambda r: (r['round'], r['shard'], r['gamma'], r['delta'], r['line-5 pair']))
    for i, r in enumerate(rows):
        r['id'] = i
    with open(out, 'w', encoding='utf-8') as fh:
        for r in rows:
            fh.write(json.dumps(r) + '\n')
    print(len(rows), Counter((r['round'], r['stratum'], r['separated by']) for r in rows))
    return 0


# ------------------------------------------------------------------ W1 again


def decider(row):
    return N.decider([list(p) for p in row['pa']], [tuple(e) for e in row['bi']])


def w1_replay(D, g, d):
    """find_witness's first loop, with the search's rng: (extra, eps, try, a, b, models)."""
    rng = random.Random(repr((D.G.pa, D.G.bi, g, d)))
    for extra in (1, 2):
        for eps in (F(1, 10), F(1, 1000)):
            for t in range(4):
                ms = O.w1_models(D.G, g, d, rng, eps, extra)
                for a, b in PAIRS:
                    if second_check(ms[a], ms[b], g, d)[0]:
                        return extra, eps, t, a, b, ms
    return None


def cf_prob(M, events):
    """P(events) in M, written again (not D12's Model.prob): events (v, ((u, y), ...), x) with
    labels, read through M.iota. For each value of the latents, a dynamic
    program over the needed vertices in order; its state holds, for each world, the values of
    the vertices that a later vertex still reads. A vertex's values in the worlds that do not
    fix it come from its law at the distinct arguments those worlds give it."""
    G = M.G
    events = [(v, tuple(sorted((u, M.iota(u, y)) for u, y in s)), M.iota(v, x))
              for v, s, x in events]
    worlds = sorted(set(s for _, s, _ in events))
    nw = len(worlds)
    wd = [dict(s) for s in worlds]
    need = set(v for v, _, _ in events)
    for v in range(G.n - 1, -1, -1):  # parents come before their children
        if v in need:
            need |= set(G.pa[v])
    order = sorted(need)
    want = defaultdict(list)
    for v, s, x in events:
        want[v].append((worlds.index(s), x))
    # after vertex order[k], keep the vertices that some later vertex reads
    keep = [sorted(set(q for w in order[k + 1:] for q in G.pa[w]) & set(order[:k + 1]))
            for k in range(len(order))]
    out = F(0)
    for us in itertools.product(*M.lat):
        pu = F(1)
        for p, _ in us:
            pu *= p
        u = tuple(x for _, x in us)
        states = {(): pu}  # key: tuple over kept vertices (in order) of per-world value tuples
        kept = []
        for k, v in enumerate(order):
            ui = tuple(u[i] for i in G.inc(v))
            pos = [kept.index(q) for q in G.pa[v]]
            new = defaultdict(F)
            if any(v in wd[w] and wd[w][v] != x for w, x in want[v]):
                states = {}  # a world fixes v to another value than an event asks
                break
            for st, p in states.items():
                args = [None if v in wd[w] else tuple(st[j][w] for j in pos) for w in range(nw)]
                dist = sorted(set(a for a in args if a is not None), key=repr)
                at = {a: i for i, a in enumerate(dist)}
                allowed = [set(M.dom[v]) for _ in dist]
                for w, x in want[v]:  # only the values that the events allow
                    if args[w] is not None:
                        allowed[at[args[w]]] &= {x}
                for vals in itertools.product(*[sorted(x, key=repr) for x in allowed]):
                    row = tuple(wd[w][v] if args[w] is None else vals[at[args[w]]]
                                for w in range(nw))
                    pr = M.laws[v].joint(ui, tuple(dist), vals) if dist else F(1)
                    if pr:
                        full = dict(zip(kept, st))
                        full[v] = row
                        new[tuple(full[q] for q in keep[k])] += p * pr
            states, kept = new, keep[k]
        out += sum(states.values(), F(0))
    return out


def pstar(M):
    """P*, written again: {(X, a): P(the vertices outside X take a's values | do(X = a's))}."""
    G, out = M.G, {}
    assigns = list(itertools.product(*M.dom))
    lat = list(itertools.product(*M.lat))
    for a in assigns:
        ks = []
        for us in lat:
            pu = F(1)
            for p, _ in us:
                pu *= p
            u = tuple(x for _, x in us)
            ks.append((pu, [M.laws[v].kernel(tuple(u[i] for i in G.inc(v)),
                                             tuple(a[q] for q in G.pa[v]), a[v])
                            for v in range(G.n)]))
        for X in range(1 << G.n):
            s = F(0)
            for pu, k in ks:
                pr = pu
                for v in range(G.n):
                    if not X >> v & 1:
                        pr *= k[v]
                s += pr
            out[(X, a)] = s
    return out


def second_check(m1, m2, g, d):
    """The certificate again, by cf_prob and pstar."""
    p1, p2 = cf_prob(m1, d), cf_prob(m2, d)
    if not (p1 and p2):
        return False, 'delta impossible', None, None
    c1, c2 = cf_prob(m1, g + d) / p1, cf_prob(m2, g + d) / p2
    if c1 == c2:
        return False, 'same conditional', c1, c2
    s1, s2 = pstar(m1), pstar(m2)
    if s1 != s2:
        return False, 'P* differs', c1, c2
    if any(s1[(0, a)] == 0 for a in itertools.product(*m1.dom)):
        return False, 'observed law not positive', c1, c2
    return True, 'ok', c1, c2


# ------------------------------------------------------------------ check


def check_row(row):
    D = decider(row)
    g, d = (list(x) for x in ast.literal_eval(row['line-5 pair']))
    t0 = time.time()
    res = {'id': row['id']}
    w = w1_replay(D, g, d)
    if w is None:
        res['W1'] = None
        res['seconds'] = round(time.time() - t0, 1)
        return res
    extra, eps, t, a, b, ms = w
    ok, why, c1, c2 = second_check(ms[a], ms[b], g, d)
    res.update({'W1': {'extra': extra, 'eps': str(eps), 'try': t, 'pair': [a, b],
                       'conditionals': [str(c1), str(c2)]},
                'second check': [ok, why]})
    res.update(analyse(D, g, d, ms[a], ms[b], a, b))
    res['seconds'] = round(time.time() - t0, 1)
    return res


def ancestors(G, vs):
    need = set(vs)
    for v in range(G.n - 1, -1, -1):
        if v in need:
            need |= set(G.pa[v])
    return need


def cross_world(G, events):
    """The vertices that the events need, that two or more worlds leave unfixed, and that lie
    strictly below a vertex some world fixes: only there can two worlds give a vertex different
    arguments, so only there can W1's couplings differ (a vertex read at one argument has the
    same law, its kernel, in all three of W1's models)."""
    worlds = [dict(s) for s in set(s for _, s, _ in events)]
    fixed = set(u for w in worlds for u in w)
    below = set()
    for v in range(G.n):
        if (fixed | below) & set(G.pa[v]):
            below.add(v)
    need = ancestors(G, [v for v, _, _ in events])
    return sorted(v for v in need & below if sum(v not in w for w in worlds) >= 2)


def conditional(M, g, d):
    p = cf_prob(M, d)
    return cf_prob(M, g + d) / p if p else None


def hybrid(m1, m2, vs):
    """m1 with the laws of the vertices vs taken from m2 (the same kernels: W1's models differ
    only in the couplings, so P* is m1's)."""
    laws = [m2.laws[v] if v in vs else m1.laws[v] for v in range(m1.G.n)]
    return O.Model(m1.G, m1.dom, m1.lat, laws, m1.iota)


def chain_models(D, g, d, q):
    """(A, B, the chain's edges) for each chain of q (g + d: the joint, or d), B the model in
    which q has probability 0."""
    for _, ms in O.w3_models(D, g, d, q, F(0), (F(0), F(1))):
        A, B = (ms[F(0)], ms[F(1)]) if cf_prob(ms[F(1)], q) == 0 else (ms[F(1)], ms[F(0)])
        yield A, B, [e for e, L in zip(D.G.bi, A.lat) if len(L) > 1]


def noise_test(D, g, d, q, mode='args', size=10 ** 6, seed='G1'):
    """For each chain of q: does generic noise, correlated through every latent among the
    query's ancestors, separate A and B? Delta at one random point with weights up to `size`
    (a zero is a proof of Delta = 0 up to a chance of about deg / size, Schwartz-Zippel)."""
    edges = [e for e in D.G.bi if set(e) <= ancestors(D.G, [v for v, _, _ in g + d])]
    out = []
    for A, B, ce in chain_models(D, g, d, q):
        t0 = time.time()
        nA, nB = (N.noisy(M, mode, seed, tuple(edges), 2, size) for M in (A, B))
        delta = cf_prob(nA, g + d) * cf_prob(nB, d) - cf_prob(nB, g + d) * cf_prob(nA, d)
        out.append({'chain edges': ce, 'separates': delta != 0,
                    'seconds': round(time.time() - t0, 1)})
        print('  chain', len(out), ce, delta != 0, out[-1]['seconds'], flush=True)
    return out


def analyse(D, g, d, m1, m2, a, b):
    """Structure of the query, where W1's pair differs, and the noise test (section 13)."""
    G = D.G
    ev = g + d
    vs = sorted(set(v for v, _, _ in ev))
    anc = ancestors(G, vs)
    cw = cross_world(G, ev)
    c1 = conditional(m1, g, d)
    alone = [v for v in cw if conditional(hybrid(m1, m2, {v}), g, d) != c1]
    res = {
        'directed edges': sum(len(p) for p in G.pa), 'bidirected edges': len(G.bi),
        'total order': all(i - 1 in G.pa[i] for i in range(1, G.n)),
        'pair vertices': vs, 'gamma vertices': sorted(set(v for v, _, _ in g)),
        'subscript vertices': sorted(set(u for _, s, _ in ev for u, _ in s)),
        'worlds': len(set(s for _, s, _ in ev)),
        'events per vertex in delta': {str(v): sum(1 for w, _, _ in d if w == v) for v in vs},
        'latents among ancestors': [list(e) for e in G.bi if set(e) <= anc],
        'cross-world vertices': cw, 'coupling alone separates at': alone,
    }
    res['chains of the joint'] = [ce for _, _, ce in chain_models(D, g, d, g + d)]
    res['chains of delta'] = [ce for _, _, ce in chain_models(D, g, d, d)]
    return res


# ------------------------------------------------------------------ the noise again, and C1


def noise(inp, out, opt):
    """The noise test of `noise_test` (mode 'laws', two components, weights up to 10^6) on the
    rows --ids (comma-separated), chains of the joint, and of delta if --delta 1."""
    rows = {r['id']: r for r in load(inp)}
    done = {x['id'] for x in load(out)}
    t0, until = time.time(), float(opt.get('--until', 540))
    for i in [int(x) for x in opt['--ids'].split(',')]:
        if i in done or time.time() - t0 > until:
            continue
        row = rows[i]
        D = decider(row)
        g, d = (list(x) for x in ast.literal_eval(row['line-5 pair']))
        t1 = time.time()
        size = int(opt.get('--size', 10 ** 6))
        res = {'id': i, 'size': size, 'joint': noise_test(D, g, d, g + d, 'laws', size)}
        if opt.get('--delta') == '1':
            res['delta'] = noise_test(D, g, d, d, 'laws', size)
        res['seconds'] = round(time.time() - t1, 1)
        with open(out, 'a', encoding='utf-8') as fh:
            fh.write(json.dumps(res) + '\n')
        print(i, res['seconds'], [c['separates'] for c in res['joint']], flush=True)
    return 0


def cross(inp, out, opt):
    """D12's own verify_pair on the W1 pair that `check` found, for the rows --ids: the two
    evaluations (D12's Model.prob and interventional, this file's cf_prob and pstar) must give
    the same verdict and the same conditionals."""
    rows = {r['id']: r for r in load(inp)}
    done = {x['id'] for x in load(out)}
    t0, until = time.time(), float(opt.get('--until', 540))
    for i in [int(x) for x in opt['--ids'].split(',')]:
        if i in done or time.time() - t0 > until:
            continue
        row = rows[i]
        D = decider(row)
        g, d = (list(x) for x in ast.literal_eval(row['line-5 pair']))
        t1 = time.time()
        extra, eps, t, a, b, ms = w1_replay(D, g, d)
        ok, why, c1_, c2_ = O.verify_pair(ms[a], ms[b], g, d)
        ok2, why2, d1, d2 = second_check(ms[a], ms[b], g, d)
        res = {'id': i, 'verify_pair': [ok, why, str(c1_), str(c2_)],
               'second check': [ok2, why2, str(d1), str(d2)],
               'agree': (ok, c1_, c2_) == (ok2, d1, d2), 'seconds': round(time.time() - t1, 1)}
        with open(out, 'a', encoding='utf-8') as fh:
            fh.write(json.dumps(res) + '\n')
        print(json.dumps(res), flush=True)
    return 0


def rescue_tally(inp, out, opt):
    """For the rows --ids: on every chain of the joint, every R of lemma B8.4 as the search
    tries it (one vertex, or both ends of one bidirected edge) and every response h (a value
    or 'T'), what B[h] does: delta' still impossible, or possible and forcing gamma' (the
    rescue condition fails), or a rescue (it holds; the search found none)."""
    rows = {r['id']: r for r in load(inp)}
    t0, until = time.time(), float(opt.get('--until', 540))
    for i in [int(x) for x in opt['--ids'].split(',')]:
        if time.time() - t0 > until:
            break
        row = rows[i]
        D = decider(row)
        g, d = (list(x) for x in ast.literal_eval(row['line-5 pair']))
        G, tally, t1 = D.G, Counter(), time.time()
        for A, B, ce in N.chains(D, g, d):
            for R in [(v,) for v in range(G.n)] + list(G.bi):
                for x in itertools.product(*[B.dom[v] + ('T',) for v in R]):
                    m = N.rescued(B, dict(zip(R, x)))
                    pd = cf_prob(m, d)
                    kind = ('delta impossible' if pd == 0 else
                            'delta forces gamma' if cf_prob(m, g + d) == pd else 'RESCUE')
                    tally[(len(R), kind)] += 1
        res = {'id': i, 'tally': {f'{k[0]} vertices, {k[1]}': v for k, v in sorted(tally.items())},
               'seconds': round(time.time() - t1, 1)}
        with open(out, 'a', encoding='utf-8') as fh:
            fh.write(json.dumps(res) + '\n')
        print(json.dumps(res), flush=True)
    return 0


def c1(D, g, d, seed):
    """Candidate C1, recoupling at one vertex: W1's base model M (value sets one larger than the
    labels, noise 1/10, drawn with `seed`) against M with one cross-world vertex's responses
    coupled independently (the same kernels, so the same P*). Returns the first vertex for
    which the exact certificate holds (second_check), with the two conditionals, or None."""
    ms = O.w1_models(D.G, g, d, random.Random(seed), F(1, 10), 1)
    for v in cross_world(D.G, g + d):
        ok, why, x1, x2 = second_check(ms['orig'], hybrid(ms['orig'], ms['indep'], {v}), g, d)
        if ok:
            return v, str(x1), str(x2)
    return None


def free_model(G, k):
    """Every vertex has the values 0..k-1 and answers independently and uniformly at every
    argument; no latent is read. Every assignment of values to the responses at finitely many
    arguments has positive probability here, so an event of zero probability here is
    impossible in every model with these value sets."""
    dom = [tuple(range(k)) for _ in range(G.n)]
    lat = [[(F(1), 0)] for _ in G.bi]
    laws = []
    for v in range(G.n):
        base = O.Law('table', dom[v], [(F(1, k), lambda a, u, x=x: x) for x in range(k)])
        laws.append(O.Law('indep', dom[v], base=base))
    return O.Model(G, dom, lat, laws, lambda v, x: x)


def implication(D, g, d):
    """For value sets {0, 1} and {0, 1, 2}: is delta' possible, and is delta' and not gamma'
    (gamma' is one event) possible? With {0, 1}: 'implies' (delta' forces gamma', so the
    conditional is 1 in every model where delta' is possible), 'excludes' (it is 0), 'neither',
    or 'delta impossible'."""
    out = {}
    for k in (2, 3):
        M = free_model(D.G, k)
        pd, pgd = cf_prob(M, d), cf_prob(M, g + d)
        out[str(k)] = ('delta impossible' if pd == 0 else 'implies' if pgd == pd else
                       'excludes' if pgd == 0 else 'neither')
    return out


def implication_run(inp, out, opt):
    done = {x['key'] for x in load(out)}
    t0, until = time.time(), float(opt.get('--until', 540))
    for row in load(inp):
        key = row.get('id', row['line-5 pair'] + json.dumps([row['pa'], row['bi']]))
        if key in done or time.time() - t0 > until:
            continue
        D = decider(row)
        g, d = (list(x) for x in ast.literal_eval(row['line-5 pair']))
        with open(out, 'a', encoding='utf-8') as fh:
            fh.write(json.dumps({'key': key, 'values': implication(D, g, d)}) + '\n')
    left = len(load(inp)) - len(load(out))
    print(f'{left} rows left')
    return 0 if left == 0 else 2


def four_sample(out, opt):
    """A uniform sample (--k, default 300, seed 'G1 four') of the four-vertex D-open queries that
    B9.6 recorded (phase4b_b96_partial.jsonl and the lines of phase4b_b96_count.jsonl written
    so far), one JSON line each: graph, gamma', delta', and D12's find_witness answer as B9.6
    recorded it."""
    rows = []
    for f in ('phase4b_b96_partial.jsonl', 'phase4b_b96_count.jsonl'):
        path = os.path.join(sys.argv[1], f)
        with open(path, encoding='utf-8') as fh:
            for line in fh:
                try:
                    x = json.loads(line)
                except ValueError:  # the count's last line may be half written
                    continue
                for o in x.get('open', []):
                    rows.append({'source': f, 'graph': x['graph'], 'pa': x['pa'], 'bi': x['bi'],
                                 'line-5 pair': o[2], 'B9.6': o[3]})
    uniq = {(json.dumps(r['pa']), json.dumps(r['bi']), r['line-5 pair']): r for r in rows}
    keys = sorted(uniq)
    pick = random.Random('G1 four').sample(keys, int(opt.get('--k', 300)))
    with open(out, 'w', encoding='utf-8') as fh:
        for k in sorted(pick):
            fh.write(json.dumps(uniq[k]) + '\n')
    print(f'{len(rows)} D-open rows, {len(keys)} distinct; sampled {len(pick)}')
    return 0


def c1_run(inp, out, opt):
    """C1 on each row of inp (the 330, or the four-vertex sample)."""
    done = {x['key'] for x in load(out)}
    t0, until = time.time(), float(opt.get('--until', 540))
    for row in load(inp):
        key = row.get('id', row['line-5 pair'] + json.dumps([row['pa'], row['bi']]))
        if key in done or time.time() - t0 > until:
            continue
        D = decider(row)
        g, d = (list(x) for x in ast.literal_eval(row['line-5 pair']))
        t1 = time.time()
        hit, tries = None, int(opt.get('--tries', 1))
        for t in range(tries):  # a new base model each time
            hit = c1(D, g, d, 'G1|C1|' + repr((D.G.pa, D.G.bi, g, d)) + (f'|{t}' if t else ''))
            if hit:
                break
        res = {'key': key, 'C1': hit, 'tries': tries, 'seconds': round(time.time() - t1, 1)}
        with open(out, 'a', encoding='utf-8') as fh:
            fh.write(json.dumps(res) + '\n')
    left = len(load(inp)) - len(load(out))
    print(f'{left} rows left')
    return 0 if left == 0 else 2


def load(path):
    if not os.path.exists(path):
        return []
    with open(path, encoding='utf-8') as fh:
        return [json.loads(line) for line in fh]


def check(inp, out, opt):
    rows, done = load(inp), {x['id'] for x in load(out)}
    t0, until = time.time(), float(opt.get('--until', 540))
    for row in rows:
        if row['id'] in done:
            continue
        if time.time() - t0 > until:
            break
        res = check_row(row)
        with open(out, 'a', encoding='utf-8') as fh:
            fh.write(json.dumps(res) + '\n')
        print(json.dumps(res)[:300], flush=True)
    left = len(rows) - len({x['id'] for x in load(out)})
    print(f'{left} rows left')
    return 0 if left == 0 else 2


def report(paths, opt):
    """report RPRIME CHECK NOISE C1_330 FOUR C1_FOUR CROSS IMPLICATION RESCUE: the recorded
    output (a path that does not exist is skipped; C1 on the 330 is the check's 'coupling alone'
    field, so pass '-' for C1_330, and '-' for NOISE, which was not run to the end)."""
    rows = {r['id']: r for r in load(paths[0])}
    chk = {x['id']: x for x in load(paths[1])}
    print(f'R\' rows: {len(rows)}; checked: {len(chk)}')
    print('by round and stratum:', dict(sorted(Counter((r['round'], r['stratum'])
                                                      for r in rows.values()).items())))
    w1 = Counter(None if x['W1'] is None else
                 (x['W1']['extra'], x['W1']['eps'], x['W1']['try'], tuple(x['W1']['pair']))
                 for x in chk.values())
    print('W1 again (extra, eps, try, pair):', dict(w1))
    sc = Counter(tuple(x.get('second check', [None, 'no W1'])) for x in chk.values())
    print('second check:', dict(sc))
    fail = [i for i, x in chk.items() if x.get('second check', [False])[0] is not True]
    print('FAILING (an R suspect if confirmed):', fail)

    def dist(key, f=lambda v: v):
        return dict(sorted(Counter(f(x[key]) for x in chk.values() if key in x).items(),
                           key=lambda kv: repr(kv[0])))
    print('form of the line-5 pair:', dict(Counter(
        tuple(len(e) for e in ast.literal_eval(rows[i]['line-5 pair'])) for i in chk)))
    print('pair equal to the query:', dict(Counter(
        rows[i]['line-5 pair'] == f'({rows[i]["gamma"]}, {rows[i]["delta"]})' for i in chk)))
    print('directed edges:', dist('directed edges'))
    print('bidirected edges:', dist('bidirected edges'))
    print('total order:', dist('total order'))
    print('worlds:', dist('worlds'))
    print('vertices of the pair:', dist('pair vertices', tuple))
    print('gamma\'s vertex:', dist('gamma vertices', tuple))
    print('subscript vertices:', dist('subscript vertices', tuple))
    print('events of delta\' at vertex 4 (the sink):',
          dist('events per vertex in delta', lambda e: e.get('4', 0)))
    contrast = Counter()
    for i in chk:
        d = ast.literal_eval(rows[i]['line-5 pair'])[1]
        vals = defaultdict(set)
        for v, _, x in d:
            vals[v].add(x)
        contrast[tuple(sorted(v for v, xs in vals.items() if len(xs) > 1))] += 1
    print('vertices where delta\' asks both values (in different worlds):', dict(contrast))
    rel = Counter()
    for i in chk:
        g, d = ast.literal_eval(rows[i]['line-5 pair'])
        (w, sw, xw), = g
        same = [e for e in d if e[0] == w]
        rel['no event at gamma\'s vertex in delta\'' if not same else
            'an event there with gamma\'s value, in another world' if any(e[2] == xw for e in same)
            else 'an event there with the other value'] += 1
    print('gamma\'s vertex in delta\':', dict(rel))
    print('latents among the ancestors:', dist('latents among ancestors', len))
    print('cross-world vertices:', dist('cross-world vertices', tuple))
    print('coupling alone separates at:', dist('coupling alone separates at', tuple))
    print('  ... nowhere:', sum(1 for x in chk.values() if x.get('W1') and
                                not x['coupling alone separates at']))
    print('  ... at gamma\'s vertex:', sum(1 for x in chk.values() if x.get('W1') and
                                         set(x['gamma vertices']) &
                                         set(x['coupling alone separates at'])))
    print('chains of the joint:', dist('chains of the joint', len))
    print('chains of delta\':', dist('chains of delta', len))
    print('chains of the joint through a latent:', dist(
        'chains of the joint', lambda cs: sum(1 for c in cs if c)))

    def size(i):
        x = chk[i]
        return (x['directed edges'] + x['bidirected edges'], x['directed edges'],
                len(rows[i]['line-5 pair']))
    print('the smallest (directed + bidirected edges):')
    for i in sorted((i for i in chk if 'directed edges' in chk[i]), key=size)[:8]:
        r, x = rows[i], chk[i]
        print(f"  id {i} ({r['stratum']}, round {r['round']}): pa {r['pa']} bi {r['bi']} "
              f"pair {r['line-5 pair']}; W1 conditionals {x['W1']['conditionals']}; "
              f"coupling alone at {x['coupling alone separates at']}")
    if len(paths) > 2 and os.path.exists(paths[2]):
        nz = load(paths[2])
        print(f'noise again, laws, two components, weights up to 10^6, on {len(nz)} rows:')
        for x in nz:
            j = [c['separates'] for c in x['joint']]
            dl = [c['separates'] for c in x.get('delta', [])]
            print(f"  id {x['id']}: chains of the joint {len(j)}, separating {sum(j)}; "
                  f"chains of delta' {len(dl)}, separating {sum(dl)}; {x['seconds']} s")
    if len(paths) > 6 and os.path.exists(paths[6]):
        cr = load(paths[6])
        print(f'D12\'s verify_pair on the same W1 pair, {len(cr)} rows: agree on',
              sum(x['agree'] for x in cr), '; verify_pair ok on', sum(x['verify_pair'][0] for x in cr),
              '; ids', [x['id'] for x in cr])
    for k, name in ((7, 'implication'), (8, 'rescue')):
        if len(paths) > k and os.path.exists(paths[k]):
            xs = load(paths[k])
            if name == 'implication':
                print(f'does delta\' force gamma\' (value sets 0..k-1), {len(xs)} rows:',
                      dict(Counter((x['values']['2'], x['values']['3']) for x in xs)))
                print('  ids where it is not (neither, neither):',
                      [x['key'] for x in xs if (x['values']['2'], x['values']['3']) !=
                       ('neither', 'neither')])
            else:
                t = Counter()
                for x in xs:
                    t.update(x['tally'])
                print(f'the joint rescues of the search\'s shapes on {len(xs)} rows (every chain of'
                      f' the joint, every R and h):', dict(t))
                print('  rows with a rescue:', [x['id'] for x in xs
                                                if any('RESCUE' in kk for kk in x['tally'])])
    for k, name in ((3, 'C1 on the 330'), (5, 'C1 on the four-vertex sample')):
        if len(paths) > k and os.path.exists(paths[k]):
            cs = load(paths[k])
            hit = [x for x in cs if x['C1']]
            print(f'{name}: {len(hit)} of {len(cs)} separated; at vertex',
                  dict(Counter(x['C1'][0] for x in hit)))
            if k == 5:
                four = load(paths[4])
                print('  sample:', len(four), 'rows; D12\'s find_witness in B9.6:',
                      dict(Counter(r['B9.6'] for r in four)))
                wit = {r['line-5 pair'] + json.dumps([r['pa'], r['bi']]): r['B9.6'] for r in four}
                print('  separated by C1, by D12\'s witness:',
                      dict(Counter(wit[x['key']] for x in cs if x['C1'])))
                print('  not separated by C1, by D12\'s witness:',
                      dict(Counter(wit[x['key']] for x in cs if not x['C1'])))
    return 0


def main():
    args = sys.argv[2:]
    opt = {a: args[i + 1] for i, a in enumerate(args) if a.startswith('--')}
    if args and args[0] == 'collect':
        return collect(args[1], args[2:5])
    if args and args[0] == 'check':
        return check(args[1], args[2], opt)
    if args and args[0] == 'rescue':
        return rescue_tally(args[1], args[2], opt)
    if args and args[0] == 'cross':
        return cross(args[1], args[2], opt)
    if args and args[0] == 'noise':
        return noise(args[1], args[2], opt)
    if args and args[0] == 'four-sample':
        return four_sample(args[1], opt)
    if args and args[0] == 'implication':
        return implication_run(args[1], args[2], opt)
    if args and args[0] == 'c1':
        return c1_run(args[1], args[2], opt)
    if args and args[0] == 'report':
        return report(args[1:], opt)
    raise SystemExit(__doc__)


if __name__ == '__main__':
    sys.exit(main())
