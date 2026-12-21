# Design note: B9, conjecture R′ by the path channel

*19 December 2026, after `v4.438`. Section "B9" of `docs/design-phase4b.md`, which v4.421
left not started. The owner asked how `Idc.lemmaP` and the path channel could serve as the
rescue's coin.*

*No Lean has been written for this note, and nothing in it has been built or checked. The
sizes are estimates. Read section 5 before section 4: the crux is not where B8.5 placed it.*

Sizes: S is up to about 150 lines of Lean, M is 150 to 400, L is more than 400.

**The answer in brief.**

* **The target is not R′ directly.** Lemma B8.4 already reduces non-identifiability of a
  case-D residual query to one combinatorial statement, the **rescue condition**: some `R`
  and `h` with `P_{B[h]}(δ′ ∧ ¬γ′) > 0`. B8.5's open problem is only that the condition is
  *checked per query* rather than derived. So B9's task is to derive the rescue condition
  from the hypotheses, and Lemma B8.4 does the rest. This is a smaller target than it looks.
* **The two obstacles B8.5 names are the two things the path channel is built for.** B8.5
  says a rescue through one latent cannot suffice in general, because γ′ and the rescued
  vertex may be linked only through several latents, with a collider in δ′. But the channel
  is built along a back-door path of any length, and determinants multiply over its trek
  segments (`BPath.det_Me`, `det2_trek`, `det2_mul`), so extra latents cost nothing; and
  every collider on the path already gets a chain whose end is its observation, with Lemma P
  stated *on the event that those observations are* `0` (`W_event`). A collider in δ′ is an
  observed collider, which is the channel's native case, not its obstruction.
* **The real crux is the conjunction** (section 5). Lemma P is a one-path, one-bit statement:
  a 2×2 matrix with nonzero determinant, i.e. two bits that are dependent. The rescue
  condition is about δ′ as a whole. B8.5's own note that line 4's NO gives a d-connecting
  path *for each event of* δ′ is the warning: several channels, and the owner has already
  recorded (B7.2) that rescues can cancel, as the chain models cancel on D12's W4 cases.
* **B9.0 has been run** (section 6, `verification/phase4b_b90.py`): **no residual query of
  D12's corpus has δ′ of one event at all**, in case D or case J. The single-event case is
  vacuous, so the conjunction is not the crux but the entire problem.
* **Recommended order: B9.4 first** (R_M.2, independent of all of this), then the minimal
  real case the measurement exposes — `|γ′| = 1`, `|δ′| = 2`, which is 99 % of case D.

## 1. What has to be produced

From B8.4, with `A` and `B` the chain models of a case-D query:

> there are `R` — one observed vertex, or several observed children of one latent — and
> response functions `h_v` for `v ∈ R`, such that some unit of `B[h]` satisfies δ′ and
> fails γ′.

Everything else is proved: the `★` construction, agreement on P\*, the limit as `ε → 0`, and
the reductions of B5.1. Nothing in B9 needs a polynomial or a cancellation argument, which is
what makes this worth attempting at all.

## 2. What the hypotheses hand you

A NO of line 4 gives, for each event of δ′, a d-connecting path from γ′ to it in the twin
graph (B8.5). That path, not a guess, is the intended source of `R` and `h`.

## 3. What Lemma P gives

`Idc.lemmaP`: with the latents as roots and `W` outside `X`, under **every** `do(x)`, the
2×2 matrix of the bit at position `k − 1` of the back-door path and the bit at `y₀`, on the
event that every coordinate of every node of `W` is `0`, has nonzero determinant.

Three features matter here, and all three are already proved:

1. **Arbitrary path length and arbitrary latents.** The bits are sums of noise terms along
   treks between colliders (`bit_end`, `bit_left`, `bit_coll`, `bit_chain`), and `det_Me`
   multiplies trek determinants along the path. Nothing degrades with length.
2. **Colliders are handled, not avoided.** Each collider `v t ∉ W` gets a chain `cc t i`
   whose end is its observation `oη t`; Lemma P conditions on those observations.
3. **Robust to the intervention.** The determinant is nonzero under every `do(x)`, so the
   query's subscripts do not destroy the dependence.

A nonzero 2×2 determinant is exactly the statement that the two bits are **dependent**. Any
dependence yields a joint value where one bit holds and the other fails. That is the shape
the rescue condition wants.

## 4. The intended bridge (B9.2)

For δ′ a **single** event:

1. Take the d-connecting path of section 2 and check it is a `BPath` (B9.1).
2. Build `chanSpec` along it. Let `R` be the vertices carrying the channel's bits at the δ′
   end, and `h` the response functions the channel's noise realizes there.
3. Lemma P gives a nonzero determinant, hence a joint assignment of the two bits with δ′'s
   bit set and γ′'s bit clear.
4. Pull that assignment back through the channel to a unit of `B[h]`: the rescue condition.
5. Lemma B8.4 concludes.

Step 4 is the one that is not a corollary of anything. Lemma P lives in a purpose-built bit
network, `doModel (BN (chanSpec P U))`; B8.4 needs a unit of the case-D chain model `B[h]`.
The channel has to be *embedded into* `B` as the response functions `h`, with `★` handled.
Values in the channel are maps `PK V → ZMod 2`, which suggests room for an extra coordinate
alongside whatever the chain models of B5 and B7 already use, but this has not been checked
and it is where the work is.

## 5. The crux, which is not where B8.5 put it

B8.5 lists as obstacle 2 that a rescue through one latent cannot suffice in general, with
several latents and a collider in δ′, and says that is where a counterexample would be looked
for first. Section 3 is the argument that the path channel removes exactly that obstacle:
length and colliders are what `det_Me` and the collider chains were built to absorb.

What it does **not** remove is the conjunction. Lemma P relates **two bits**. δ′ is a list of
events, and line 4's NO gives one path per event. Three problems follow, none addressed by
Lemma P:

* **Several channels at once.** Each event of δ′ needs its own path, hence its own channel.
  They share vertices, so their noise terms are not independent and the determinants do not
  simply multiply.
* **Cancellation.** The owner has already recorded (B7.2) that several rescues can cancel,
  as the chain models cancel on D12's W4 cases. Two channels can each carry a bit and jointly
  carry nothing.
* **The rescue set must be one `R`.** B8.4 allows one observed vertex, or several observed
  children of **one** latent. Several channels will in general want rescue vertices spread
  over several latents, which B8.4 as proved does not permit. Either B8.4 is generalised
  first, or the channels must be arranged to land in one `R`.

If B9 fails, this is where. A counterexample to R′ should therefore be looked for in queries
with δ′ of several events whose paths share vertices — not, as B8.5 suggests, in long paths
with many latents.

## 6. B9.0, the measurement: run, and decisive

`verification/phase4b_b90.py` (27 s; recorded output `phase4b_b90_output.txt`) takes every
residual query of D12's corpus, splits it by case with `phase4b_r_cases.case_of`, and
histograms the size of the line-5 pair.

| | `|δ′| = 1` | `|δ′| = 2` | `|δ′| = 3` |
| --- | --- | --- | --- |
| case D (1 081) | **0** | 1 071 | 10 |
| case J (7 138) | **0** | 7 123 | 15 |

`|γ′| = 1` in 1 080 of the 1 081 case-D queries; the cross-tab is `(1,2)`: 1 070, `(1,3)`: 10,
`(2,2)`: 1.

**Three consequences.**

1. **B9.2 is vacuous.** There is no single-event case to prove. The plan of section 4, as a
   standalone first theorem, is dead.
2. **The crux of section 5 is the whole problem**, not a later difficulty. Any theorem here
   has to handle several channels from the start.
3. **But the minimal real case is small and sharp**: one event of γ′, two of δ′, which is
   99 % of case D. That is two channels into one bit, with B8.4's single-`R` constraint. It
   is a far better-defined target than "the conjunction", and it is where B9 should start if
   it starts at all.

**A new side-result worth taking.** That no residual query anywhere in the corpus has
`|δ′| = 1` — 8 219 of 8 219 — looks structural rather than accidental. A lemma *"a residual
line-5 pair has `|δ′| ≥ 2`"* would turn the vacuity of B9.2 into a theorem and sharpen the
statement of the phase. It is small, and nothing else here depends on it.

## 7. Units

| Unit | Size | Content |
| --- | --- | --- |
| B9.0 | — | **Done** (section 6): no residual query has `|δ′| = 1`. |
| B9.1 | S | **Answered** (section 11): not in `G`; the channel must be built in the twin graph. |
| B9.2 | — | **Dropped as vacuous** by B9.0. |
| B9.2′ | M | The minimal real case: `|γ′| = 1`, `|δ′| = 2`. Two channels into one bit, landing in one `R`. |
| B9.3 | L | The general conjunction, if B9.2′ goes through. |
| B9.5 | S | **Searched** (section 10), and generalised: `ctfCheck` never fails below length 2. |
| B9.4 | S | R_M.2: **searched** (section 9). The repair is a lemma, not a reordering. |
| B9.6 | — | **Counted, partial** (section 12): D-open on four vertices far exceeds 768; arc-free D-open is not one shape; the 56 without a D12 witness are all separated by a joint rescue. |

Given B9.0, B9.4 is now the recommended next unit outright: B9.2 is gone, B9.2′ is a harder
start than the note first assumed, and B9.4 does not depend on any of it. It is the cheapest
open item in the phase. It also closes
the one part of R_M on which B10's searches give no evidence, since the search reads L1 and
L2 NOs as exact and would not have noticed an L2 NO with a `zeroQ` joint after M (B14.9).
It should probably be done before B9 regardless of section 6's answer.

## 8. Risks

**R1. Hypothesis mismatch** (decided by B9.1). Lemma P needs the latents as roots and
`Disjoint W X`. In the rescue setting `X` is the query's subscript set and `W` carries the
colliders' observations; that these can always be kept disjoint is not obvious.

**R2. The transfer in step 4 is the work**, and it may not go through: `B[h]`'s value
structure has to accommodate the channel's coordinates.

**R3. Direction and shape.** Lemma P carries the bit from `W0` to `y₀` along a back-door
path. That line 4's path is a back-door path in `Idc/BackdoorPath`'s sense, and oriented the
right way, is assumed here and not checked.

**R4. Nothing here is verified.** Section 9 aside, this note was written from reading
`Idc/LemmaP`, `Idc/PathChannel` and `docs/design-phase4b.md` sections B7, B8 and B14, without
building the library. Every claim about what `det_Me` and the collider chains absorb is a
reading of their statements and documentation, not a proof that they apply here.


## 9. B9.4: R_M.2 searched, and where the gap really is

`verification/phase4b_b94.py` (about 5 minutes; recorded output `phase4b_b94_output.txt`;
exit 1 on a counterexample).

**The gap is in line 5, not in the order of the lines.** Line 3's rule is *joint zeroQ →
YES*, with no condition on δ at all; δ's own zeroQ is line 1's business. Line 5 instead asks
for **both** `ctfCheck(γ ∧ δ)` and `ctfCheck(δ)`:

```python
cd, cj = D.check(d) != 'fail', D.check(g + d) != 'fail'   # ctfCheck = zeroQ || def6
if cd and cj: YES
...
NO, 'L2' if cj else NO, 'residual'
```

So a pair whose joint is zeroQ while δ merely fails `ctfCheck` is answered NO, although its
conditional is 0 wherever δ is possible. That is R_M.2's whole content, and it is a weaker
rule at line 5 than at line 3 — not a consequence of M running after line 3.

### 9.1 The configuration is common

Over the first 150 graph classes of B10's corpus, 740 635 pairs with γ one event and δ one to
three: **81 616 have the joint zeroQ while δ fails `ctfCheck`**, 11 % of all pairs. The
configuration is not exotic.

The smallest, on the graph whose only edge is `V0 → V1`:

```
γ = V0 = 0
δ = V1 = 0,  V1_{v0=0} = 1
```

δ alone is `fail`, not `zero`: its two events sit on syntactically different copies. Only
**given γ's `V0 = 0`** are `V1` and `V1_{v0=0}` the same copy, and then they contradict each
other — and `check` answers `zero` on the joint.

**That is the point.** Line 3's zeroQ test is *evidence-aware*, not purely syntactic: it
already sees the merges the evidence forces. Which is why all 81 616 are caught at line 3,
before M runs at all.

### 9.2 `idcStarM` never reaches one

| Search | Runs | L2 NOs | M rewrote or dropped | Reached |
| --- | --- | --- | --- | --- |
| D12's corpus | 38 817 | 163 | — | **0** |
| Four vertices, part-A shapes (`\|δ\| ≤ 2`) | 109 980 | 880 | 23 103 | **0** |
| Four vertices, part-A4 shapes (`\|δ\| = 3`) | 557 440 | 2 101 | 123 025 | **0** |

706 237 runs, 3 144 L2 NOs, M active in 146 128 of them, and the case does not occur once.
Wider time-boxed runs over the same corpus (2.4 M queries, not recorded here because a time
bound is not reproducible) found the same.

### 9.3 So the repair is a lemma, not a reordering

Section 7 offered two routes: run line 3 again after M, or prove M preserves non-`zeroQ`. The
evidence points at the second, which is also the cheaper: **no change to the algorithm, only
a lemma that discharges the extra hypothesis of `idcStarM_exact`.**

> **R_M.2.** If `zeroQ(γ′ ∧ δ)` is false then `zeroQ(γ″ ∧ δ″)` is false, where
> `(γ″, δ″) = mergeStep(γ′, δ)`.
>
> *Sketch.* By `mergedN_sound` every `rwAtom` moves an event to a copy that `Merged`
> certifies equal under the evidence, and by `Merged.eval_eq` those copies agree on every
> unit where the evidence holds. So `γ″ ∧ δ″` holds exactly where `γ′ ∧ δ` holds
> (`holds_rwSeq`), apart from the dropped δb whose probability cancels (B15's
> `cond_eq_of_split`). A `zeroQ` of `γ″ ∧ δ″` therefore certifies that `γ′ ∧ δ` holds on no
> unit.

**The open step, and it is the whole difficulty.** The sketch closes only if line 3's zeroQ
is **complete** for evidence-forced contradictions, not merely sound: it must already decide
every contradiction that the merges can expose. Section 9.1's example shows it catches at
least one such. That it catches all of them is not shown, and nothing in the searches above
bears on it — they show that M never *exposes* a new one, which is the same statement one
level down.

If that completeness fails, the fallback is the first route after all: repeat line 3's test
on `(γ″, δ″)` after M, which is sound for the same reason line 3 is.

### 9.4 Scope

Four observed vertices, binary labels, `|δ| ≤ 3`, γ of one event, part-A and part-A4 shapes
only, and the Python port throughout — no Lean was built for this section. Nothing here
searched γ of two events, five vertices, or labels beyond `{0, 1}`.


## 10. B9.5: `ctfCheck` on short conjunctions

`verification/phase4b_b95.py` (about 2 minutes; recorded output `phase4b_b95_output.txt`;
exit 1 on a failure).

Section 6 proposed a lemma *a residual line-5 pair has `|δ′| ≥ 2`*. The true statement is
both stronger and simpler, and it is about `ctfCheck` alone, with no reference to the
algorithm or to which states it can reach:

> **Lemma.** `ctfCheck G U q = true` whenever `q` has at most one event.
>
> **Corollary (B9.5).** Every L2 and every residual line-5 pair has `|δ′| ≥ 2`, because both
> classes ask for `ctfCheck(δ′)` to fail. L1 is the class that does not ask for it, and L1
> pairs have `|δ′|` of 0 and 1 in abundance.

### 10.1 The evidence

Exhaustive, not a sample: all 1 567 graph classes on four vertices.

| Length of the conjunction | `ok` | `zero` | `fail` |
| --- | --- | --- | --- |
| 0 | 1 567 | 0 | **0** |
| 1 | 62 744 | 0 | **0** |
| 2 (control) | 11 792 | 5 127 | 44 258 |

`fail` is abundant one event higher, so the lemma is not an artefact of a weak check.

At the level of the algorithm, on D12's corpus and on chain classes of B10's corpus, for
`idcStarA` and `idcStarM` alike: L1 NOs have `|δ′| = 0` (609) and `|δ′| = 1` (14 384 on D12,
7 881 on the four-vertex sample); **no L2 or residual pair has `|δ′| ≤ 1`, in any run.**

### 10.2 Why

`ctfCheck = zeroQ || def6`, and `def6` quantifies over pairs drawn from `vars G U q`:

```lean
def vars : Finset (V × SInterv V) :=
  ((qvars G q).map fun x => (x.1, x.2.1)).toFinset.biUnion fun k =>
    ((ancCut G k.2.dom k.1).filter fun w => w ∉ U ∧ k.2 w = none).image
      fun w => (w, minimize G k.2 w)
```

A single event does **not** give a single variable: `vars` is a bi-union over the observed
ancestors of the event's vertex, and there can be many. But every one of them has the form
`(w, minimize G a.sub w)` for the one subscript `a.sub` of the one event. `def6`'s two
conditions, through `slotW` and `slotVarW`, ask whether two subscripts agree where both are
defined. **Two minimizations of one and the same subscript cannot disagree**, so both
conditions hold for every pair, and `def6` is true. For `q = []`, `qvars` and `vars` are
empty and the quantifiers are vacuous.

One event is one world. Disagreement needs two.

### 10.3 What remains

The Lean lemma. It needs no graph theory and no part of the identification machinery: it
unfolds `def6` and shows that `slotW` and `slotVarW` hold when both subscripts come from
`minimize G a.sub`. Estimated S, and it is the smallest open item in the phase.

Scope of the evidence: four observed vertices, binary labels, the Python port. The argument
in 10.2 is read off the Lean definitions in `Ctf/Check.lean` and is not itself checked.


## 11. B9.1: the channel cannot be built in `G`

`verification/phase4b_b91.py` (about 30 seconds; recorded output `phase4b_b91_output.txt`).

`Idc.exists_bpath` needs `Disjoint Y X`, `Disjoint Y W` and `Disjoint X W`; `Idc.lemmaP`
needs `Disjoint W X` too. Section 8's risk R1 asked whether the rescue setting can meet
them. It cannot, read in `G`.

### 11.1 The measurement

Over the 1 081 case-D residual pairs of D12's corpus, with the obvious reading — `X` the
vertices the pair intervenes on, `Y` the vertices of γ′, `W` the vertices of δ′:

| Hypothesis | Holds | Fails |
| --- | --- | --- |
| `Disjoint Y X` | 396 | **685** |
| `Disjoint Y W` | 984 | 97 |
| `Disjoint X W` | 970 | 111 |
| all three | **237** | 844 |

Only 22 % of the pairs qualify, and this is not a near miss that a better choice of `W`
repairs.

### 11.2 The dominant failure is intrinsic

`Disjoint Y X` fails in 63 % of the pairs, and the first one shows why:

```
γ′ = V0 = 1
δ′ = V2_{v0=1, v1=0} = 1,   V2_{v1=1} = 0
```

γ′ asks about `V0` while δ′ intervenes on `V0`. That is not a pathological query; it is what
a counterfactual query *is*. In `G` those are one vertex, so the hypothesis is simply false,
and no choice of sets inside `G` can rescue it.

### 11.3 Where the channel does live

In the twin graph. `Ctf/Twin.lean` gives `twinG G U K : DAG (TNode K)`, whose vertices are
copies indexed by worlds; there γ′'s `V0` and the `V0` that δ′ intervenes on are **different
nodes**, and the three hypotheses become statements that can hold.

Two things make this a redirection rather than a setback:

* `exists_bpath`, `BPath` and `lemmaP` are stated for `DAG V` with `X Y W : Finset V`,
  generic in the vertex type. They apply to `twinG G U K` as a `DAG (TNode K)` unchanged.
* The twin graph is where ID\* and IDC\* already work, so nothing new has to be built to
  reach it.

### 11.4 So B9.1's answer

**Go, but only through the twin graph.** The first Lean task of B9 is no longer the channel:
it is to produce the `X`, `Y`, `W` of `twinG G U K` from a case-D residual pair and prove
the three disjointness facts there. Until that is done, section 4's step 2 has nothing to
build on.

This also sharpens R1 of section 8, which read the question as open. It is not open; it is
settled negatively for `G`, and the work it implies — the transport of the pair into the
twin graph — is a new unit, **B9.1′**, ahead of B9.2′ in the order.

Scope: D12's corpus, the Python port, and the reading of `X`, `Y`, `W` given above. A
different reading of those three sets in `G` was not searched, though 11.2 is an argument
that none can work.


## 12. B9.6: case D-open on four vertices (v5.3)

`verification/phase4b_b96.py`; recorded output `phase4b_b96_output.txt` (**partial**, see
12.1), with the raw lines `phase4b_b96_partial.jsonl` and `phase4b_b96_settled.jsonl`.

*Why this section.* Another conversation reported numbers from a scratch script outside the
repository, `phase4b_b97.py`: on the four-vertex corpus, 768 D-open queries, 138 of them "arc-free"
with shapes outside a list in an earlier draft of this section, and 29 D-open queries without a
witness at budget 4. Neither that script nor the draft (`b96.patch`) is in the repository or on the
server, and the draft was not applied. Everything below is this unit's own count, from the
definition in `docs/design-phase4b.md`, section B5.5. It replaces the draft's claim, in its 12.3,
that arc-free D-open is uniform on four vertices.

### 12.1 What is counted, and how much of it

* **Corpus.** B10's part A (`docs/design-phase4b.md`, section B10), enumerated by
  `phase4b_four`'s own functions: the 1 567 ADMGs on four observed vertices up to renaming, every
  query of two or three events, labels in {0, 1}, at most two subscript vertices, one query per
  orbit under label swaps; 16 056 units, 12 031 508 queries.
* **D-open** (B5.5, as `phase4b_r_cases` computes it). D12's `decide` (`idcStarA`'s port, test
  T1) says NO, residual. The line-5 pair is in case D (`case_of`). The chain models with noise
  1/1000 are no witness (`noisy_chain_witness`).
* **Arc** means a bidirected edge, as elsewhere in the repository. Two readings of "arc-free" are
  counted, because the draft's own definition is not available:
  (a) the graph has no arc;
  (b) every chain of the joint runs without a latent, so B8.1's `H` has no arc.
* **Partial.** The count covers 246 of the 1 567 classes completely: classes 0 to 221 in
  `phase4b_four.graphs` order and the other 24 classes without an arc. That is 1 989 of the 16 056
  units and 921 544 queries. It is **not a uniform sample**: the classes from 222 on, which have
  the larger DAGs, are not yet counted. The rest runs as one process on the server, resumable,
  into `phase4b_b96_count.jsonl`. That file is committed only when it is done.

### 12.2 The count so far [checked, partial]

| | queries | residual | case J | case D | D-chain | **D-open** |
| --- | --- | --- | --- | --- | --- | --- |
| 246 classes | 921 544 | 249 162 | 223 698 | 25 464 | 24 225 | **1 239** |
| D12 (three vertices), for comparison | 38 817 | 8 219 | 7 138 | 1 081 | 942 | 139 |

**1 239 D-open queries on 246 of 1 567 classes, against the reported 768 on all of them.** The
partial count already exceeds 768. The report's number therefore cannot be part A under B5.5's
definition: it used another corpus or another definition, and which one cannot be told without
its script. The share of case D that is D-open is 4.9 % here, against 12.9 % on D12.

Every D-open pair has `|γ′| = 1` and `|δ′| = 2`, and in every one the line-5 pair is the query
itself (no line-4 move was made). D12's witness search at budget 4, seeded per query as
`phase4b_four.classify` seeds it, found W1 for 926, W4 for 207, W1+ for 50, and **nothing for 56**
(12.4).

### 12.3 Arc-free D-open is not uniform on four vertices [checked, partial]

**Reading (a): none** [checked, all 31 classes without an arc]. None of the 31 classes without
an arc has a D-open query. This is what B8.1 leads one to expect, though it is not proved. Without
an arc, `H = G`, and a residual query has `idcStarA`'s NO on `G = H`. On D12, a NO on `H` always
came with `Δ ≢ 0` (B8.1's converse, checked there, not proved), which makes the query D-chain.
Reading (a) is empty here, not 138.

**Reading (b): 679 of the 1 239**, in **31 shapes** of the line-5 pair, with the vertices renamed
in order of appearance. The other 560 have some chain through a latent. The largest shapes:

| queries | γ′ | δ′ |
| --- | --- | --- |
| 84 + 84 | `V0 = 0` | `V1_{v0=0,v2=0} = 0`, `V1_{v0=0,v2=1} = 0 or 1` |
| 80 + 80 | `V0 = 0` | `V1_{v2=0} = 0`, `V1_{v2=1} = 0 or 1` |
| 40 + 40 | `V0 = 0` | `V1 = 0`, `V1_{v2=0} = 0 or 1` |
| 40 + 40 | `V0 = 0` | `V1_{v0=0} = 0`, `V1_{v0=0,v2=0} = 0 or 1` |
| 32 + 32 | `V0_{v1=0} = 0` | `V2_{v1=0,v3=0} = 0`, `V2_{v1=0,v3=1} = 0 or 1` |
| 20 + 20 | `V0 = 0` | `V1_{v0=0} = 0`, `V1_{v0=1,v2=0} = 0 or 1` |
| 18 | `V0 = 0` | `V1_{v0=1} = 0`, `V2_{v0=0} = 0` |
| 16 + 16 | `V0_{v1=0} = 0` | `V2_{v1=0} = 0`, `V2_{v1=0,v3=0} = 0 or 1` |

The other 16 shapes hold 37 queries, and 13 of them occur once. In 646 of the 679, δ′ reads one
vertex at two arguments, as in B5.5's smallest D-open query. In 33, δ′'s two events sit at two
different vertices, for example `V1_{v0=1} = 0`, `V2_{v0=0} = 0`. The full list is in the
recorded output.

**The correction.** Arc-free D-open is not one shape on four vertices, under either reading.
Under (a) the class is empty. Under (b) it has 31 shapes already on 246 classes, and the count is
not done, so more may come. A lemma for D-open cannot be stated for one shape and extended by
symmetry. Section 6's caution about several channels applies here too: in 33 of the 679
latent-free queries, δ′'s events sit at two vertices.

### 12.4 The 56 D-open queries without a witness at budget 4: all settled [checked]

The list was taken from the partial count at the time of the run (the 43 seen first, and 13
since). For each, `phase4b_b96.py settle` asks `idcStarM` (`phase4b_b14.decide_m`), and on a
residual NO runs B10's own search with decider m: `phase4b_four.classify` on the line-5 pair
(rescue 1 and 2, noise, correlated noise, D12's generators) and the two B11 tests.

| | queries |
| --- | --- |
| `idcStarM` NO, residual, same line-5 pair as `idcStarA` | 56 |
| case D | 56 |
| separated by **rescue 2** (lemma B8.4, two vertices sharing a latent) | **56** |
| a B11 test says YES | 0 |
| **left unsettled (candidates)** | **0** |

* **a. `idcStarM`**: NO, residual, on all 56. Step M changes nothing on any of them.
* **b. B10's search**: the joint rescue at two vertices that share a latent separates every one,
  exactly, so each is not identifiable by lemma B8.4. None needed noise or D12's generators.
* **c. Run #6** covered all 56 in part A, which reached all 16 056 units. It decided them with
  `idcStarM` and searched them with `classify` on the same pair. The rescue does not use the
  seed, so run #6 found the same rescue, consistent with its zero suspects.

Every chain of these 56 runs through latents: two chains through one latent each (42), three
chains through one, one and two (12), four through one each (2). None is in reading (b)'s class.
They lie on two DAGs, `V0 → V1, V0 → V2` (27) and `V0 → V1, V0 → V2, V1 → V2, V0 → V3, V1 → V3`
(27), and two on `V0 → V1, V0 → V2, V1 → V2, V0 → V3`. In each, δ′'s two events sit at two
different vertices with γ′ = `V0 = 0` (or `V3 = 0` before renaming).

**What this says** [argued]. D12's generators (W1, W1+, W3, W4) failing at budget 4 is a fact
about D12's search, not about the query. The rescue of B8.4, which `find_witness` does not try,
settles every such query found so far. The reported 29 are not available to compare.

### 12.5 What remains

* The rest of the count (classes 222 to 1 566, 14 067 units), running on the server as one
  process. When it is done: its totals, reading (b)'s shapes, and step 12.4 on the new queries
  without a witness, in a later unit.
* Scope: four observed vertices, binary labels, part A's shapes only (no A4), the Python ports,
  no Lean.
