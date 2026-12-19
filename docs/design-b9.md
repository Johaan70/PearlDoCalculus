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
| B9.1 | S | Paper go/no-go: does line 4's d-connecting path satisfy `BPath`'s hypotheses, and can `W` always be chosen disjoint from the query's subscripts? If not, Lemma P needs a variant and B9 is re-scoped. |
| B9.2 | — | **Dropped as vacuous** by B9.0. |
| B9.2′ | M | The minimal real case: `|γ′| = 1`, `|δ′| = 2`. Two channels into one bit, landing in one `R`. |
| B9.3 | L | The general conjunction, if B9.2′ goes through. |
| B9.5 | S | The side-result of section 6: a residual line-5 pair has `|δ′| ≥ 2`. |
| B9.4 | S | R_M.2, independent of the above: run line 3 after M, or prove M preserves non-`zeroQ`, and drop the extra hypothesis of `idcStarM_exact`. |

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

**R4. Nothing here is verified.** This note was written from reading
`Idc/LemmaP`, `Idc/PathChannel` and `docs/design-phase4b.md` sections B7, B8 and B14, without
building the library. Every claim about what `det_Me` and the collider chains absorb is a
reading of their statements and documentation, not a proof that they apply here.
