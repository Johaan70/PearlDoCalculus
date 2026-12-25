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
| B9.6 | — | **Counted** (section 12; partial at v5.3, complete at v5.7): 50 760 D-open queries on four vertices, not 768; arc-free D-open is not one shape (434 shapes under reading (b), none under (a)); the 1 401 without a D12 witness are all separated by a joint rescue at two vertices. |
| G1 | — | **Checked** (section 13): the five-vertex search's 330 R′ suspects are all exact W1 separations (no R suspect); rescue and noise fail on them, recoupling one vertex (C1) separates all 330 but not all of case D; the noise retest at large weights is left. |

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


## 12. B9.6: case D-open on four vertices (v5.3; complete at v5.7)

`verification/phase4b_b96.py`; recorded output `phase4b_b96_output.txt`, with the raw lines
`phase4b_b96_count.jsonl` (the whole count) and `phase4b_b96_settled.jsonl` (step 12.4). At v5.3
the count was partial (246 of the 1 567 classes, in `phase4b_b96_partial.jsonl`, kept because G1
used it). Unit H1 (v5.7) records the whole count and replaces the partial figures throughout this
section.

*Why this section.* Another conversation reported numbers from a scratch script outside the
repository, `phase4b_b97.py`: on the four-vertex corpus, 768 D-open queries, 138 of them "arc-free"
with shapes outside a list in an earlier draft of this section, and 29 D-open queries without a
witness at budget 4. Neither that script nor the draft (`b96.patch`) is in the repository or on the
server, and the draft was not applied. Everything below is this unit's own count, from the
definition in `docs/design-phase4b.md`, section B5.5. It replaces the draft's claim, in its 12.3,
that arc-free D-open is uniform on four vertices.

### 12.1 What is counted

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
* **Complete** [checked]. The count covers all 1 567 classes and all 16 056 units, and its
  query count is part A's 12 031 508, the number runs #3 and #6 of `four-vertices.yml` counted. No
  query ran out of memory. The file's first 854 lines are v5.3's partial lines, unchanged; the
  other 14 067 units were written by one call of `count` on the server (21 to 23 December 2026,
  99 073 s, scope `pdc-b96-count`). That call ran with the script's default of two workers (its
  units add up to 196 694 s of worker time), not as the single process that v5.3's notes
  describe. In all, 203 574 s of worker time.

### 12.2 The count [checked]

| | queries | residual | case J | case D | D-chain | **D-open** |
| --- | --- | --- | --- | --- | --- | --- |
| four vertices, all 1 567 classes | 12 031 508 | 3 887 697 | 3 489 259 | 398 438 | 347 678 | **50 760** |
| D12 (three vertices), for comparison | 38 817 | 8 219 | 7 138 | 1 081 | 942 | 139 |

**50 760 D-open queries, on 1 471 of the 1 567 classes, against the reported 768.** The
report's number therefore cannot be part A under B5.5's definition: it used another corpus or
another definition, and which one cannot be told without its script. The share of case D that is
D-open is 12.7 %, close to D12's 12.9 %. The partial count's 4.9 % came from the smaller DAGs of
classes 0 to 221: it was not a uniform sample.

Every D-open pair has `|γ′| = 1` and `|δ′| = 2`, and in every one the line-5 pair is the query
itself (no line-4 move was made). D12's witness search at budget 4, seeded per query as
`phase4b_four.classify` seeds it, found W1 for 40 408, W4 for 7 039, W1+ for 1 912, and **nothing
for 1 401** (12.4).

### 12.3 Arc-free D-open is not uniform on four vertices [checked]

**Reading (a): none** [checked, all 31 classes without an arc]. None of the 31 classes without
an arc has a D-open query. This is what B8.1 leads one to expect, though it is not proved. Without
an arc, `H = G`, and a residual query has `idcStarA`'s NO on `G = H`. On D12, a NO on `H` always
came with `Δ ≢ 0` (B8.1's converse, checked there, not proved), which makes the query D-chain.
Reading (a) is empty here, not 138.

**Reading (b): 26 381 of the 50 760.** The other 24 379 have some chain through a latent. The
shape of a query is its line-5 pair with the vertices renamed in order of first appearance (γ′
first). Written that way, the 26 381 have **618 shapes**. Some of these differ only in the order
in which two events of δ′, or two entries of one subscript, are written. Up to that order there
are **434 shapes**, 28 of them held by a single query. Labels are not identified: `V1 = 0` and
`V1 = 1` give two shapes. The largest, up to that order:

| queries | γ′ | δ′ |
| --- | --- | --- |
| 1 799 + 1 799 | `V0 = 0` | `V1_{v0=0,v2=0} = 0`, `V1_{v0=0,v2=1} = 0 or 1` |
| 1 172 + 1 172 | `V0 = 0` | `V1_{v2=0} = 0`, `V1_{v2=1} = 0 or 1` |
| 756 | `V0_{v1=0} = 0` | `V2_{v1=0} = 0`, `V2_{v1=1} = 0` |
| 656 | `V0_{v1=0} = 0` | `V1_{v2=0} = 0`, `V1_{v2=1} = 0` |
| 618 + 503 | `V0 = 0` | `V1_{v0=0} = 0`, `V1_{v0=0,v2=0} = 0` (618) or `1` (503) |
| 440 + 328 | `V0 = 0` | `V1 = 0`, `V1_{v2=0} = 0` (440) or `1` (328) |
| 411 | `V0 = 0` | `V1_{v0=0} = 0`, `V2_{v0=1} = 0` |
| 323 + 323 | `V0 = 0` | `V1_{v0=0} = 0`, `V1_{v0=1} = 0 or 1` |

The full lists, in both forms, are in the recorded output. In 24 186 of the 26 381, δ′ reads one
vertex at two arguments, as in B5.5's smallest D-open query. In 2 195, δ′'s two events sit at two
different vertices, for example `V1_{v0=0} = 0`, `V2_{v0=1} = 0`.

**The correction.** Arc-free D-open is not one shape on four vertices, under either reading.
Under (a) the class is empty. Under (b) it has 434 shapes even up to the order of events and
subscript entries. A lemma for D-open cannot be stated for one shape and extended by symmetry.
Section 6's caution about several channels applies here too: in 2 195 of the 26 381 latent-free
queries, δ′'s events sit at two vertices.

### 12.4 The 1 401 D-open queries without a witness at budget 4: all settled [checked]

At v5.3, 56 of them were settled, from the partial count. Unit H1 settled the 1 345 that the rest
of the count added, in the same way (`phase4b_b96.py settle`, one worker, 282 s). For each,
`idcStarM` (`phase4b_b14.decide_m`) is asked, and on a residual NO B10's own search runs with
decider m: `phase4b_four.classify` on `idcStarM`'s line-5 pair (rescue 1 and 2, noise, correlated
noise, D12's generators) and the two B11 tests.

| | v5.3 | new in H1 | all |
| --- | --- | --- | --- |
| `idcStarM` NO, residual | 56 | 1 345 | 1 401 |
| its line-5 pair is the query itself, as `idcStarA`'s | 56 | 971 | 1 027 |
| its line-5 pair has γ′ rewritten by step M, δ′ the same | 0 | 374 | 374 |
| case D | 56 | 1 345 | 1 401 |
| separated by **rescue 2** (lemma B8.4, two vertices sharing a latent) | 56 | 1 345 | **1 401** |
| a B11 test says YES | 0 | 0 | 0 |
| **left unsettled (candidates)** | 0 | 0 | **0** |

* **a. `idcStarM`**: NO, residual, on all 1 401. On 374 of the new ones step M rewrites γ′ (for
  example `V3_{v0=0} = 0` becomes `V3_{v1=0} = 0`) and leaves δ′ as it was; the answer stays NO,
  residual, case D.
* **b. B10's search**: the joint rescue at two vertices that share a latent separates every one,
  exactly. None needed noise or D12's generators. Where step M rewrote γ′, the rescue separates the
  rewritten pair. Step M's rewrite is an equality in every model where δ has positive probability
  (the one `idcStarM_sound` rests on), so the original query is separated too [argued]. Each of the
  1 401 is therefore not identifiable, by lemma B8.4.
* **c. Run #6** covered all 1 401 in part A, which reached all 16 056 units. It decided them with
  `idcStarM` and searched them with `classify` on the same pair. The rescue does not use the
  seed, so run #6 found the same rescue, consistent with its zero suspects.

Every chain of these 1 401 runs through latents: two chains through one latent each (845), three
through one, one and two (294), one chain through two latents (240), four through one each (15),
one through one (7). None is in reading (b)'s class. In every one, δ′'s two events sit at two
different vertices. They lie on 27 DAGs and 577 classes. The DAGs with the most are
`V0 → V1, V0 → V2, V1 → V2, V1 → V3, V2 → V3` (199), `V0 → V1, V0 → V2, V1 → V2, V1 → V3` (140) and
`V0 → V1, V0 → V2, V1 → V2, V2 → V3` (121).

**What this says** [argued]. D12's generators (W1, W1+, W3, W4) failing at budget 4 is a fact
about D12's search, not about the query. The rescue of B8.4, which `find_witness` does not try,
settles every such query on four vertices. The reported 29 are not available to compare.

### 12.5 What remains

* Nothing of the count. It is complete, and no D-open query on four vertices is left without a
  separation.
* Scope: four observed vertices, binary labels, part A's shapes only (no A4), the Python ports,
  no Lean. Every D-open query here is separated, by D12's generators (49 359) or by rescue 2
  (1 401). That bears on R for these queries, not on R′ (B8.5), which is about correlated noise:
  the count did not test correlated noise on the D-open queries. Nothing is proved.

## 13. G1: the R′ suspects of the five-vertex search (v5.5)

Asked by the owner after rounds 1 to 3 of `five-vertices.yml` (section F1 of
`docs/design-phase4b.md`): collect the R′ suspects, check each W1 separation exactly, classify them,
and say why the joint rescue and the noise constructions fail on them. Script
`verification/phase4b_g1.py`; recorded output `phase4b_g1_output.txt`; raw lines in the files named
below. Python ports only, exact arithmetic, no Lean. Run here under the server's rules (one process,
900M, `nice -n 19`), beside F2's rerun and B9.6's count.

### Verdict

* **All 330 are W1 separations that check exactly.** No one fails, so **none is an R suspect**.
* **R′ is new on five vertices.** Four-vertex run #6 had none in any part. On five vertices it is
  mostly in five-event queries.
* **What they share**: δ′ asks for **both values of one vertex in two worlds**, almost always the sink
  (320 of 330). The separation lives in the **coupling** of a vertex's answers at different arguments,
  which P\* never sees: **recoupling one vertex** of W1's model already separates, in all 330, and at
  γ′'s own vertex in 298.
* **Why rescue 1 and 2 fail** [checked]: every rescue of the search's shapes either leaves δ′
  impossible or makes δ′ force γ′. **Why the noise fails** is only partly settled: the search's test
  is one random point with small weights, and a retest with large weights did not fit on this server
  (13.4).
  **[Corrected in G2, section 14: the noise does not fail. The search's noise step ran out of memory on
  every one of these rows, and B8.2's family separates all 330, and round 4's 122.]**
* **Candidate "rescue 3"**: C1, recoupling at one vertex [checked]. It covers all 330, but on a
  four-vertex sample only the queries where D12 itself found W1 (241 of 300). It is not a construction
  for case D in general, and nothing is proved.

### 13.1 The 330 [checked]

Fetched as in F2: the report artifacts of round 1 (run 50850036332, 77 rows), round 2 (run
50977784212, 130) and round 3 (run 51070972452, 123), through the server's stored git credential,
token not printed. All 330 rows are in `verification/phase4b_g1_rprime.jsonl` (round, shard, stratum,
graph, γ, δ, line-5 pair, and an `id` used below). Every row was tagged `W1` by the search; none
`W1+` or `W4`. They are 330 distinct queries.

| stratum | round 1 | round 2 | round 3 | form of the line-5 pair |
| --- | --- | --- | --- | --- |
| B14 | 70 | 103 | 93 | (1, 4) in 248, (1, 3) in 18 (line 4 changed the query) |
| T13 | 7 | 24 | 30 | (1, 3) |
| O13 | 0 | 3 | 0 | (1, 3) |

A row's stratum is read off its form and graph: B14 is the only (1, 4) stratum, and a (1, 3) query
on a graph with a directed path through all five vertices is T13. The counts agree with each report's
lines `B14 case D: W1`, `T13 case D: W1` and `O13 case D: W1`. The 312 rows whose pair is the query
itself were never changed by line 4.

**Four vertices.** Run #6 of `four-vertices.yml` (id 49374675285, its report fetched the same way)
lists **`R' suspects: only D12's generators separate: 0`**, over part A (12 031 508 queries), part A4
(27 155 380) and part B (9 814 400, of which 236 062 had five events). There, every case-D query was
separated by rescue 1, rescue 2, independent noise or correlated noise.

### 13.2 W1 again, exactly [checked]

For each row, `check` replays the search's witness step on the line-5 pair. The search ran
`phase4b_oracle.find_witness` with the generator `random.Random(repr((pa, bi, γ′, δ′)))`; the replay
uses the same seed, so it draws the same W1 models in the same order. It takes the first pair that
passes the certificate. The certificate is then computed by this file's own evaluator (`cf_prob`, a
second implementation of the counterfactual probability, and `pstar`, of P\*): the same P\* (every
intervention on observed vertices, every value), a positive observed law, δ′ possible in both,
different conditionals.

* **330 of 330 pass.** W1 is found with value sets one larger than the labels, noise 1/10, models
  `orig` against `indep`, at the first draw in 328 rows (the second draw in one, the third in one).
* **D12's own check agrees** on the 123 rows where it is fast (the rows whose check took at most
  15 s, and the smallest). D12's `verify_pair` (`Model.prob`, `interventional`) gives the same verdict
  and the same two conditionals as the second evaluation, in every one (`phase4b_g1_cross.jsonl`).
* **No row fails**, so no row becomes an R suspect.

What a W1 separation proves: the line-5 pair is not identifiable for some value sets. The query is
then not identifiable by the reductions of B5.1, as everywhere in the search.

### 13.3 The common structure [checked]

Raw lines per row in `phase4b_g1_check.jsonl`; counts from `phase4b_g1_output.txt`.

* **Graphs.** 5 to 10 directed edges (mostly 7 or 8), 1 to 9 bidirected edges. 239 lie on a
  total-order graph. Three have a single bidirected edge (ids 78, 141, 242).
* **The pair.** γ′ is one event, at vertex 1, 2 or 3 in 319 rows (0 in 8, the sink in 3). δ′ has
  three or four events in three to five worlds. **δ′ has two or more events at the sink in 307 rows**
  (two in 205, three in 94, four in 8). The subscripts use vertices 0 to 3.
* **A contrast in δ′.** In 320 rows, δ′ asks **both values of one vertex in different worlds**: the
  sink in 277, vertex 3 in 27, both in 13, vertex 2 in 3 (once with the sink). A typical δ′ holds `V4_{v1=0} = 0` and
  `V4_{v1=1} = 1`.
* **γ′'s vertex in δ′.** δ′ has an event at γ′'s vertex in another world in 253 rows: with γ′'s
  value in 150, with the other value in 103. In 77 it has none.
* **Where W1's pair differs.** W1's three models have the same kernels, the law of a vertex's answer
  at one argument, so they differ only in how a vertex's answers at *different* arguments go together.
  That matters only at a vertex that two worlds can give different arguments: a vertex that the
  events need, that two worlds leave unfixed, below a fixed vertex. There are two to four such
  vertices in a row (four in 236). **Recoupling just one of them** (`orig` with that vertex's law taken from
  `indep`; same kernels, so same P\*) **changes the exact conditional in every one of the 330**: at
  four vertices in 102 rows, at three in 187, at two in 39, at only the sink in 2. **At γ′'s own
  vertex in 298.**
* **Chains.** The joint has 13 to 169 chains (B7.1; quartiles 49, 64, 86). In 5 rows every chain lies at
  one vertex (B8.1's `H` has no latent). δ′ has about as many chains.
* **The smallest**, by directed plus bidirected edges (eight):
  id 219, `V0 → V1 → V2 → V3`, `V1, V3 → V4`, `V0 ↔ V4, V1 ↔ V2, V2 ↔ V4`,
  `P(V2_{v1=0} = 0 | V2_{v0=0} = 1, V3 = 0, V4_{v1=0} = 0, V4_{v1=1} = 1)`;
  id 258, `V0, V1 → V2 → V3 → V4`, `V0 → V3`, `V0 ↔ V1, V0 ↔ V4, V1 ↔ V4`,
  `P(V2_{v0=0,v1=0} = 0 | V4 = 0, V4_{v0=0} = 1, V4_{v0=0,v1=0} = 0, V4_{v0=0,v1=1} = 0)`;
  and ids 186, 35, 61, 141 (the output lists them). The smallest T13 rows have nine edges.

**A worked case, and a hypothesis it refutes.** Id 78 (T13) has one latent:
`V0 → V1, V2, V3`, `V1 → V2, V3, V4`, `V2 → V3, V4`, `V3 → V4`, `V1 ↔ V4`, and asks
`P(V0 = 0 | V4 = 0, V4_{v0=0} = 0, V4_{v0=1} = 1)`. With `V0 ∈ {0, 1}` this is 1 in every model:
`V0 = 1` would give `V4 = V4_{v0=1} = 1` by consistency, against `V4 = 0`. With a third value
`V0 = 2` is allowed, and the conditional depends on how `V4_{v0=0}`, `V4_{v0=1}`, `V4_{v0=2}` go
together, which P\* does not fix [argued]. It looked as if all R′ queries might be identifiable with
binary values. **They are not** [checked, `implication`]: on a model in which every vertex answers
freely, so that an event of probability 0 there is impossible in every model with those value sets,
δ′ forces neither value of γ′ in 322 of the 330 even with values {0, 1}. Only 8 behave like id 78:
δ′ forces γ′ in 5, rules it out in 2, and is impossible in 1 (ids 59, 78, 147, 153, 162, 253, 258,
298). With three values, δ′ forces neither in all 330.

### 13.4 Why rescue 1 and 2 and the noise fail

**The joint rescue (B8.4)** [checked, and in the search]. The search tried every chain of the joint,
every `R` of one vertex or of both ends of one bidirected edge, and every response `h` (a value or
`T`), and found no `h` with `P_{B[h]}(δ′ ∧ ¬γ′) > 0`. `rescue` repeats this with the second evaluator
on 23 of the rows (`phase4b_g1_rescue.jsonl`): 80 138 rescued models, **none a rescue**.
* **In 69 809 of them δ′ stays impossible.** The rescue does not undo what makes δ′ impossible in
  `B`. Typically that is the contrast at the sink, which needs the sink to see two different
  arguments in two worlds and answer them differently.
* **In 10 329, δ′ becomes possible but forces γ′**: whenever δ′ holds in `B[h]`, so does γ′.

So the rescue condition fails on both counts, and the four-vertex cases never showed this. What these
tallies do not give is a reason that covers every rescue shape at once. That is the question of the
noise.

**The noise** [checked by the search; the retest here did not finish]. Lemma B8.1 explains why
*independent* noise fails only where `idcStarA` says YES on `H`; that is not checked here. For
*correlated* noise the search evaluated Δ at **one random point**, with weights up to 9 (one
component) and up to 99 (two components, and the mode `args`), on every chain of the joint, and
found Δ = 0 every time. A zero at one point is evidence, not proof: Schwartz–Zippel bounds the chance
of a false zero by the degree over the range, and for these degrees a range of 99 bounds nothing.
* **Why it matters.** Every joint rescue, with coins on any set of latents, lies inside B8.2's noise
  family. So *if* Δ ≡ 0 on that family, no rescue of any shape built on the chain models of the joint
  can separate these queries [argued]. **Conjecture R′ as B8.5 states it would then be false on them**,
  while W1 shows they are not identifiable. R itself is not touched.
**[Corrected in G2, section 14.]** The search did not find Δ = 0 on these rows. On every one of them
its noise step ran out of memory, at the cap of 2 500 MiB, before it finished, and the query went on
to W1. G2's modular test finds Δ ≢ 0 on all 452 rows of rounds 1 to 4, so the "if" below is false.

* **The retest.** The same family with weights up to 10⁶ and then 10⁴, on the rows with the fewest
  chains (318, 153, 118), did not fit on the server: the first run reached 780 MB of the 900M cap
  after about 20 minutes without finishing a row, and was stopped; a second, on the 14 chains of id 153 at
  10⁴, did not finish one chain in ten minutes. **It is left undone.** It needs a faster evaluation of
  noisy chain models (modular arithmetic at a random point would do) or a runner with more memory.

### 13.5 A candidate, C1, and what it covers [checked; nothing proved]

**C1, recoupling at one vertex.** Take W1's base model `M` (random tables, value sets one larger than
the labels, noise 1/10) and a vertex `v` that two worlds of the pair can give different arguments.
`M_v` is `M` with `v`'s answers at different arguments made independent, kernels unchanged, so P\* is
unchanged. The pair `(M, M_v)` is a witness if the exact certificate holds.

* **On the 330: all covered.** 13.3's "recoupling one vertex" is C1 with the search's own `M`.
  Conditionals are exact; P\* is equal because the kernels are, and `pstar` checked it on the full
  W1 pair.
* **On four vertices** (`phase4b_g1_four_sample.jsonl`, a seeded uniform sample of 300 of the 41 667
  distinct D-open queries B9.6 has recorded so far; `phase4b_g1_c1_four4.jsonl`): with up to four
  base models, **C1 separates 241**, all of them queries where D12's search had found W1. It misses
  all 37 where D12 found only W4, all 9 with only W1+, all 7 with no D12 witness, and 6 with W1. With
  one base model it separates 189 (`phase4b_g1_c1_four.jsonl`).
* **So C1 is the W1 mechanism made local, not a general rescue 3.** On four vertices every case-D
  query is also separated by B8.4's rescue or by noise (run #6, 13.1). On the 330 that family fails
  and C1 works. **"Rescue or C1" covers both sets** [checked], but that is two constructions, not
  one.

**What would be needed for a proof** [argued]. A statement of the form: if δ′ asks both values of a
vertex `w` in two worlds whose arguments to some vertex `v` can differ, and γ′ reads `v` (or a
descendant of `v` through such a world), then the conditional depends on the coupling at `v`. The
data support the shape (13.3) but do not give the exact hypotheses. The 8 rows of 13.3 where δ′
decides γ′ for binary values show that value sets with a third element will have to be part of it.

### 13.6 What remains

* **The noise retest at large weights**, to settle whether Δ ≡ 0 on B8.2's family for these
  queries, and so whether conjecture R′ as stated is false on them. **[Done in G2, section 14: Δ ≢ 0
  on all of them, and R′ holds on them.]**
* **A stated, testable form of the coupling condition** in 13.5, then a test on the 330, on the
  four-vertex D-open set and on D12's case D; then a proof attempt.
* Scope: five observed vertices, labels in {0, 1}, at most two subscript vertices, the strata of F1,
  the Python ports. Nothing here is in Lean.

## 14. G2: Δ on B8.2's noise family, for the 452 R′ suspects (v5.6)

Asked by the owner after round 4 of `five-vertices.yml`, the last round (F1.7 of
`docs/design-phase4b.md`). The tasks were:
* add round 4's R′ rows to G1's list and check W1 on them as in G1;
* test, for all 452 rows, whether Δ is identically zero on the noise family of lemma B8.2, on the
  chains of the joint;
* say what follows for conjecture R′ (B8.5).

The script is `verification/phase4b_g2.py`, with recorded output `phase4b_g2_output.txt` and one result
line per row in `phase4b_g2_delta.jsonl`. It was run here under the server's rules: one process at a
time, 900M, `nice -n 19`. The arithmetic is modular, at random points. There is no Lean.

### Verdict

* **Δ is not identically zero on any of the 452 rows** [checked]. On every row, some chain of the joint
  has Δ ≠ 0 at a random point modulo 2^61 − 1. A nonzero value is a proof, not a probability: it shows
  that Δ is not the zero polynomial. So, for generic parameters of B8.2's family, the two chain models
  agree on P\* and give different conditionals [argued from B8.2 and B7.1; see 14.3]. **The correlated
  noise separates all 452.**
* **None of them is an R′ suspect.** They carry the tag because the search's noise step ran out of
  memory on them [checked]: in each of the 80 shard files of rounds 1 to 4, the number of R′ rows
  equals the count `noise step out of memory` (77, 130, 123 and 122 by round). By F1.3's design, such a
  query goes on to D12's witness search, which finds W1.
* **G1's section 13.4 was wrong** on one point. It said that the search had found Δ = 0 at one random
  point on these rows. The search never finished its noise step on them, so it found nothing about Δ.
* **What follows for R′** (14.4): these rows are not counterexamples to R′, nor evidence against it.
  They are 452 more queries on which R′'s family separates. Conjecture R′ stays open, R and R_M are not
  touched, and nothing is proved.

### 14.1 Round 4's rows, and W1 on them [checked]

* **The rows.** `phase4b_g2.py add` appended round 4's 122 R′ rows from the shard files to
  `verification/phase4b_g1_rprime.jsonl`: 452 rows in all, ids 330 to 451.
  * By stratum: B14 98, T13 21, O13 3, as the report says.
  * None repeats a row of rounds 1 to 3.
  * The report artifact (run 51151956080, artifact 17614111445) was downloaded by the owner in the
    browser and checked here to be round 4's (F1.7).
* **W1 on them,** exactly as G1 checked it (`phase4b_g1.py check`, appended to
  `phase4b_g1_check.jsonl`):
  * all 122 pass, at the first draw, with value sets one larger than the labels, noise 1/10 and the
    pair `orig` against `indep`;
  * the second evaluation (`cf_prob`, `pstar`) agrees on every one;
  * 1 840 s in all, at most 457 s for a row.
* **Over the 452,** W1 is found at the first draw in 450 rows and at a later draw in 2. G1's other
  analyses (13.3 to 13.5) were not extended to round 4.

### 14.2 The test

**The family.** It is lemma B8.2's, in the form the search used (`phase4b_dopen.noisy`, mode `args`,
two components), with every parameter free.
* **Latents.** Every latent whose bidirected edge touches a vertex the joint needs (an ancestor of an
  event) gets a second coordinate `e_l ∈ {0, 1}`. It is independent of everything else and has law
  `(t_l, 1 − t_l)`, the same in both models. There are 1 to 9 such latents in a row.
* **Vertices.** Each needed vertex `v`, given the `e` of its latents:
  * chooses a component `j ∈ {0, 1}` with law `w(v, e)`;
  * then, at each distinct argument `a` (the values of its observed parents) and independently,
    either keeps its own answer, with probability `q(v, j, e, a)[own]`, or answers `x`, with
    probability `q(v, j, e, a)[x]`.
* **What is shared and what is not.** The component is chosen once per unit, so it is shared by the
  worlds, and that is what correlates the noise across worlds. The noisy answers at different
  arguments are independent given `j` and `e`.
* **Parameters.** They are the free coordinates `y` of all these laws (a law of `m` entries has
  `m − 1`, and its last entry is `1 − Σ y`). Δ = `N_A·D_B − N_B·D_A` is a polynomial in them with
  rational coefficients. Here `A` and `B` are the chain models of a chain of the joint
  (`phase4b_g1.chain_models`, B7.1), and `B` is the one in which the joint has probability 0.
* **Why it is in B8.2** [argued]. In B8.2's proof, the probability of keeping (`p_v`) and that of a
  noisy answer (`n_v`) may also read `v`'s observed parents. Under an intervention, with every observed
  value fixed, the parents' values are fixed, so the factorisation goes through unchanged. The
  component `j` is the vertex's own randomness. The search's mode `args` already relied on this.

**Tiers** (`noisy_values`). The noisy answers first range over the labels of the pair at `v` only,
then over the labels and the junk value, then the labels and a fresh value, then every value. A
lower tier is the same polynomial with some coordinates set to 0. So a nonzero value in any tier
proves Δ ≢ 0 for the full family. A zero would move the test to the next tier. In the last tier, a
chain zero at the first point would be tested at `K = 3` independent points modulo 2^521 − 1.

**The evaluation** (`Eval`). It sums out the latents and the `e` along the vertex order (`prob`):
a latent enters at its first needed endpoint and leaves after its last. Probabilities are taken modulo
p, at a point whose coordinates are drawn uniformly from the integers modulo p, with a seed per row,
tier and point. The chain models' constants are rationals with small denominators, invertible modulo
p.

**Bounds per row** (`bounds`, in each result line). They only matter for a zero, and none occurred.
* **Degree.** Δ has total degree at most `2·(|E| + Σ_{v needed} (1 + k_v))`, where `|E|` is the
  number of noisy latents and `k_v` the number of worlds of the joint that leave `v` unfixed. Over the
  452 rows the bound is 38 to 66.
* **Error.** By Schwartz–Zippel, a nonzero Δ vanishes at one random point with probability at most
  deg/p, and at K independent points with probability at most (deg/p)^K. For a chain found zero at
  K = 3 points modulo 2^521 − 1, that is at most 2^−1544.9 per chain (the largest over the rows).
* **Coefficients.** Δ times the square of the common denominator of the chain models' constants has
  integer coefficients. The sum of their absolute values is below 2^105 to 2^198 (at most 2^197.6).
  That is below 2^521 − 1, so a zero polynomial modulo that prime would be the zero polynomial over
  the rationals. No row came near the limit (0 warnings).

**Self-test** (`selftest`, recorded in the output). On the first chain of a row, at the search's own
parameters (mode `args`, two components, seed and weights 99, the search's edges), this file's
evaluator was compared with `phase4b_dopen.noisy` plus `phase4b_g1.cf_prob`, the exact fractions
reduced modulo 2^61 − 1, and the elimination (`prob`) with the plain loop over the latents
(`prob_naive`).
* **Id 219:** all four probabilities agree (the joint and δ′, in A and B). The exact Δ at the search's
  own point is already nonzero, so the search's one-point test would have separated it, had it not
  run out of memory.
* **Id 78:** 3 of 4 agree; the fourth exact evaluation did not finish in ten minutes.
* **Id 451** (round 4): 1 of 4 agrees; the other three were stopped by the time limit.
* No disagreement anywhere. D12's own `verify_pair` on a noisy pair of id 219 did not finish in ten
  minutes, so it is not part of the check.

### 14.3 The result [checked]

From `phase4b_g2.py report`:
* **452 of 452 nonzero.** In 450 rows, Δ is nonzero already in the first tier (noise on the labels
  only). Ids 78 and 377 need the junk value too. The first point modulo 2^61 − 1 decided every row, so
  the 2^521 − 1 stage was never used.
* **Which chain.** The first chain of the joint is nonzero in 380 rows; the rest are decided by the
  22nd chain at the latest. The deciding chain has no latent of its own in 303 rows, one in 84, two in
  53, three in 11 and four in 1. In all, 972 chains were evaluated.
* **By round and stratum,** all nonzero: round 1 B14 70, T13 7; round 2 B14 103, T13 24, O13 3;
  round 3 B14 93, T13 30; round 4 B14 98, T13 21, O13 3.
* **Time:** 826 s for the 452 rows, at most 52 s for a row, well within the 900M cap. So no workflow
  was needed.
* **Getting there.** A first run with every value noisy from the start did not finish row 0 in
  25 minutes and sat at the 900M cap; it was stopped. The tiers made the test 10 to 100 times faster.

**From Δ ≢ 0 to a separation** [argued]. Take the full family (last tier).
* Δ is a nonzero polynomial, so it is nonzero on an open dense set of the parameter region, the
  interior of a product of simplices.
* In that interior, every noisy answer has positive probability, so the observed law is positive.
* `Δ ≠ 0` forces `D_A, D_B > 0`: if `D_A = 0`, then `N_A = 0` too, and Δ = 0.
* So at such a point both conditionals are defined and differ. The two models agree on P\* by B8.2,
  since the chain models do (B7.1).

### 14.4 What follows, and what does not

**For conjecture R′ (B8.5)**: for a residual case-D query, the chain models of the joint, with noise
correlated through the latents, separate the conditionals.
* **On these 452 rows R′ holds** [checked, with the step from Δ ≢ 0 argued]. The family separates each
  of them on some chain of the joint.
* So G1's conditional in 13.4 ("if Δ ≡ 0 on that family … conjecture R′ as B8.5 states it would then be
  false on them") has a false premise. **The rows give no evidence against R′.**
* What remains of G1 is that the joint rescue of B8.4, at one vertex or at both ends of one edge, does
  not separate them (the search, and 13.4's 80 138 rescued models). The noise does. That makes them
  queries of the search's class "separated only by correlated noise" (647 in round 4 alone, F1.7).
  Section 13.5's candidate C1 is therefore not needed for these rows. It stays a description of the
  W1 mechanism.
* **Not shown:** R′ in general. It remains a conjecture. The evidence for it is B8.5's small corpus,
  the four-vertex run #6, and the separations of every case-D query in the four five-vertex rounds,
  now including these 452 rows. All of it is checked; none of it is proved.

**R and R_M are not touched.** These rows were already settled as not identifiable by W1 (G1, 14.1).
The noise gives a second witness for the same verdict. No R suspect was found in the four rounds
(F1.7). Nothing here is in Lean.

**For the search** [argued; not done]. A query whose noise step runs out of memory should not be
counted with the R′ suspects. A modular evaluation like this file's would make the noise step cheap
enough to finish. The five-vertex search is stopped, so this matters only for a later search.

**Scope.** Five observed vertices, labels in {0, 1}, the strata of F1, the Python ports, and B8.2's
family with two mixture components and binary `e_l`. Δ is nonzero already in this family, so the
result holds for any larger family that contains it, and how general this one is does not matter
here.
