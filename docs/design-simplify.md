# Design note: simplifying the identifying formula

*3 December 2026. Approved by the owner on the same day, with three decisions: the IDC
denominator (S8, T5) is the last unit, after T1 and T2; sum factors go last (S7); and the
printer lists the intervened variables first (display only).*

## Goal

`lake exe idcheck` should print the textbook formulas. On the front-door graph it should
print

```
P(y | do(x)) = Σ_m P(m | x) Σ_{x'} P(y | x', m) P(x')
```

and on the back-door graph `Σ_z P(y | z, x) P(z)`. At present it prints Tian's product of
ratios of sums of `P(O)`, with empty sums and factors `1` left in place
(`docs/design-formula.md`, unit 5). On the front-door graph the computed formula is

```
Σ_{m} ((Σ_{x'} ((P(x', m, y) / (Σ_{y'} P(x', m, y'))) · ((Σ_{m'} Σ_{y'} P(x', m', y')) /
(Σ_{x''} Σ_{m'} Σ_{y'} P(x'', m', y'))) · 1)) · (Σ_∅ (((Σ_{y'} P(x, m, y')) /
(Σ_{m'} Σ_{y'} P(x, m', y'))) · 1)) · 1)
```

The simplified formula must stay **derivable**: the tool's certificate proves that the
query derives the formula it prints. So the simplification is a computable function
`Formula.simplify U : Expr V → Expr V` with a theorem
`Derives G U e (simplify U e)`, and the printer only chooses notation for the expression
that `simplify` returns.

## The dividing line

* **A proved step** changes the expression tree: a node is removed, two nodes are merged,
  or factors are reordered. Every such step is a `Derives` step, so the simplified formula
  is derivable from the query by `Derives.trans` with `Formula.idFormula_derives`.
* **A display step** changes only how a fixed tree is written: names, primes,
  parentheses, the product sign, braces in `Σ_{…}`, and the order in which a set's
  variables are listed. A display step never removes a node, so a display error can
  mislead a reader but cannot change which expression the certificate checks.

## The proved steps

Each step rewrites one node after its children are simplified, and only when its side
condition holds. The function tests the side condition with a Boolean that is proved
equivalent to the condition, so `simplify_derives` needs no hypothesis. None of the steps
uses the graph: rules 1 to 3 are not used, and the theorem holds for every `G`.

| | Rewrite | From which `Derives` constructors | Side condition |
|---|---|---|---|
| S1 | `Σ_∅ e → e` | `sum_empty` | none |
| S2 | `e · 1 → e`, `1 · e → e` | `mul_comm`, `one_mul` | none |
| S3 | `e / 1 → e` | `e → e · 1` (S2 backwards), congruence `div`, then `mul_div_cancel e one` | none (`one` is `Positive`) |
| S4 | `Σ_W P(Y \| Z, do X) → P(Y ∖ W \| Z, do X)` | `marg (Y ∖ W) Z X W`, backwards, with `(Y ∖ W) ∪ W = Y` | `W ⊆ Y`, `W` disjoint from `Z ∪ X` |
| S5 | `P(∅ \| Z, do X) → 1` | see below | `Z ∪ X ⊆ Uᶜ` |
| S6 | `P(A \| Z, do X) / P(B \| Z, do X) → P(A ∖ B \| B ∪ Z, do X)` | `chain (A ∖ B) B Z X` under congruence `div`, then `mul_div_cancel` | `B ⊆ A`, `B ∪ Z ∪ X ⊆ Uᶜ` |
| S7 | in a right-nested product, a factor that is a sum moves after the factors that are not: `s · p → p · s`, `s · (p · r) → p · (s · r)` | `mul_comm`, `mul_assoc` | none |
| S8 | `Σ_S (a · e) → a · Σ_S e`, `Σ_S Σ_T e → Σ_T Σ_S e` | `sum_mul`, `sum_comm`, `mul_comm` | `S` disjoint from `a.free`; `S`, `T` disjoint |

* **S4 on nested sums.** The pass is bottom-up, so `Σ_m Σ_y P(x, m, y)` becomes
  `Σ_m P(x, m)` and then `P(x)`.
* **S5.** Write `p = P(∅ | Z, do X)`. The chain rule with `Y = W = ∅` gives `p → p · p`
  (after `∅ ∪ ∅ = ∅` and `∅ ∪ Z = Z`, by `Derives.of_eq`). Then `p ← (p · p) / p` by
  `mul_div_cancel`, `(p · p) / p ← p / p` by congruence, and `p / p → 1` by `div_self`.
  Both cancellations need `p` to be `Positive`, which is `Z ∪ X ⊆ Uᶜ`. With S4, the sum of
  the joint law over all its variables, `Σ_x Σ_m Σ_y P(x, m, y)`, becomes `P(∅)` and then
  `1`.
* **S6** is "a ratio is a conditional". When `B = A` it gives `P(∅ | A ∪ Z, do X)`, which
  S5 turns into `1`.
* **S7** is a convention, not a law of the textbook: in a product, a factor that is a
  sum goes after the factors that are not. It is what puts `P(m | x)` before
  `Σ_{x'} …` in the front-door formula. Products stay right-nested, as `prodExpr` builds
  them, and the factors keep their order otherwise. At a product node the right factor
  is already sorted, so S7 only inserts the left factor at its place.
* **S8** pushes a sum inward past factors that do not read its variables. It is not needed
  for the front-door and back-door effects. It is what makes the denominator `Σ_Y e` of
  the IDC formula disappear when it is `1` (target T5 below), so it is the last unit.

**Worked check.** On the front-door graph (`x = 1`, `m = 2`, `y = 3`, `U = {0}`) the steps
take the computed formula `fd_idFormula` to `fdKnown` exactly:
`Σ_y P(x, m, y) → P(x, m)` (S4); `P(x, m, y) / P(x, m) → P(y | x, m)` (S6);
`Σ_m Σ_y P(x, m, y) → P(x)` (S4 twice); `Σ_x Σ_m Σ_y P(x, m, y) → P(∅) → 1` (S4, S5);
`P(x) / 1 → P(x)` (S3); the factors `1` and the `Σ_∅` go (S1, S2);
`P(x, m) / P(x) → P(m | x)` (S6); and S7 swaps the two factors under `Σ_m`. On the
back-door graph the same steps take `bd_idFormula` to `bdKnown`, and S7 does nothing. The
sets compare as `Finset`s, so `P(y | {x, m} ∪ ∅)` is `P(y | x, m)`. This was traced by
hand, not computed. Unit 2 checks it by `decide` (T1, T2).

**Not done, because it is not valid.** `Σ_S e` where `e` does not read `S` is
`|values of S| · e`, not `e`. Such a sum stays. S4 only removes a summed variable from the
event of a `prob` term. It never removes one from the conditioning set or the
intervention.

## Is a new `Derives` constructor needed?

**No.** Every step above is a composite of the constructors that exist:
`sum_empty`, `one_mul`, `mul_comm`, `mul_assoc`, `marg`, `chain`, `div_self`,
`mul_div_cancel`, `sum_mul`, `sum_comm`, and the congruence and equality steps. The phase
adds no constructor. If a later step turns out to need one, it becomes a question for the
owner and is not added. Two candidates are known, and neither is needed for the targets
here:

* cancelling a common factor, `(a · c) / (b · c) → a / b`. It is not obviously derivable
  from the list, and it would shorten Tian's ratios on larger graphs;
* `P(∅ | Z, do X) = 1` as one step. It is derivable (S5), so a constructor would only be
  a shortcut, and it is not proposed.

## The functions and the theorems

A new leaf file `Formula/Simplify.lean`, namespace `Formula`, imported by `Formula/Print`:

```lean
def simpNode (U : Finset V) : Expr V → Expr V      -- S1–S7 at one node
def simplify (U : Finset V) : Expr V → Expr V      -- bottom-up, structural recursion

theorem simplify_derives (G : DAG V) (U : Finset V) (e : Expr V) :
    Derives G U e (simplify U e)
theorem simplify_doFree {e : Expr V} (h : e.DoFree) : (simplify U e).DoFree
theorem simplify_vars (e : Expr V) : (simplify U e).vars ⊆ e.vars

def idFormulaS (G : DAG V) (U X Y : Finset V) : Expr V := simplify U (idFormula G U X Y)
theorem idFormulaS_derives  -- hypotheses of idFormula_derives
    : Derives G U (Expr.query Y X) (idFormulaS G U X Y) ∧
      (idFormulaS G U X Y).DoFree ∧ (idFormulaS G U X Y).vars ⊆ Uᶜ
```

and the same for `idcFormulaS`. `simpNode` rewrites only the node it is given, whose children
are already simplified. S4 and S6 produce a `prob` term, S5 produces `1`, S1–S3 return an
already simplified child, and S7 inserts into an already sorted product. So one bottom-up
pass is enough for S1–S7. S8 needs a second pass, by a fuel argument. `idFormula`,
`idFormula_derives` and every public statement stay as they are.

## The target theorems

In `Examples/Formula.lean`, next to the hand derivations:

* **T1** `fd_simplified : simplify {0} (idFormula fdG {0} {1} {3}) = fdKnown := by decide`.
  The simplified front-door formula is the textbook one, as an expression.
* **T2** `bd_simplified : simplify ∅ (idFormula bdG ∅ {1} {2}) = bdKnown := by decide`.
* **T3** `fd_derives_known'`: `Derives fdG {0} (Expr.query {3} {1}) fdKnown`, from
  `idFormulaS_derives` and T1. This gives a second proof of Pearl's derivation, with no
  step written by hand.
* **T4**, display: `#guard` lines that `render` of the two simplified formulas is
  `Σ_m P(m | x) Σ_{x'} P(y | x', m) P(x')` and `Σ_z P(y | z, x) P(z)`. These are tests of
  the printer, not theorems.
* **T5**, with S8, in the last unit: for `query: y | do(x), m` on the front-door graph (`m` moves
  into the intervention), the simplified IDC formula has no denominator. The denominator
  `Σ_y Σ_{x'} P(y | x', m) P(x')` becomes `1` by S8, S4, S5 and S3.
* Idempotence on the examples: `simplify U (simplify U e) = simplify U e`, by `decide`.

## The printer and the tool (display only)

* **Textbook style.** `Σ_m` without braces for one variable; products by juxtaposition;
  and a sum reaches to the end of the product it starts, so no parentheses are needed
  when S7 has put the sums last. The present conservative style ("`Σ` never reaches
  further than it seems to") stays available. The tool uses the textbook style for the
  simplified formula.
* **Order within a set.** The tool numbers the vertices topologically, so in the order of
  `V` the back-door formula would print `P(y | z, x)` where Pearl writes `P(y | x, z)`.
  The owner's decision: the printer lists the intervened variables of the query first, and
  the rest in the order of `V`. This is display only.
* **The tool** prints the simplified formula, and the unsimplified one with `--raw`. The
  certificate states `formula_eq : Formula.idFormulaS G U X Y = formula := by decide` and
  `formula_derives` from `idFormulaS_derives`, so the kernel checks that the printed term
  is the simplified formula and that the query derives it.

## Risks

* **The normal form is not canonical.** S1–S8 are a fixed list applied in a fixed order.
  On larger graphs (the napkin, for example), the result may still be a ratio of sums,
  or differ from a published form by the order of factors. Only T1, T2 and T5 are claimed.
  The phase does not claim that the output is the simplest formula.
* **Kernel time.** The certificates run `simplify` in the kernel, after `idFormula`, and
  `Finset` subset and difference tests are not free. The front-door formula takes about a
  second today. Unit 1 measures the time with `simplify` added.
* **Syntactic forms in the proofs.** `chain` and `marg` produce `(A ∖ B) ∪ B` and
  `∅ ∪ Z`. The proofs turn these into `A` and `Z` with `Derives.of_eq` and `Finset`
  lemmas. This is routine, but the side conditions have to be stated so that the lemmas
  apply.
* **Positivity side conditions** (S3, S5, S6) are checked by the function, so the theorem
  holds for every input. On the formulas of the tool they always hold, because
  `idFormula` mentions only observed variables. A wrong test would show up as a failed
  proof, not as a false theorem.
* **A terser printer is easier to misread.** Dropping parentheses relies on the
  convention that a sum reaches to the end of its product, and the printer is still not
  verified. The certificate's `toLean` term and the `#guard` tests are the checks. The
  documentation says plainly that the text is display only.
* **The tool's output changes.** The tool's examples and the outputs quoted in
  `README.md` and `docs/results.md` change with it. No frozen file and no public
  statement changes.

## Units

1. `Formula/Simplify.lean`: S1–S7, `simplify`, `simplify_derives`, `simplify_doFree`,
   `simplify_vars`, `idFormulaS`, `idcFormulaS` and their `_derives` theorems.
2. Examples: T1–T3 and idempotence. Then stop for the owner's review.
3. The printer's textbook style, with the intervened variables first, and T4.
4. The tool: the simplified formula by default, `--raw`, the certificates; then the
   documentation.
5. Last: S8 and T5, the IDC denominator.

Each unit is one commit and one tag after `CHECK OK`.

## Progress

* `v4.288`: this note. `v4.289`: the owner's decisions.
* `v4.290`: unit 1, `Formula/Simplify`. S5 uses the existing `Derives.prob_empty`
  (`DoCalc/MaxVertex`, a shorter derivation by the chain rule and one cancellation), and
  S3 is the new derived step `Derives.div_one`. A scratch evaluation confirmed that
  `simplify` takes the computed front-door and back-door formulas to `fdKnown` and
  `bdKnown`; unit 2 states it as theorems.
* `v4.291`: unit 2, in `Examples/Formula`: T1 `fd_simplified` and T2 `bd_simplified` by
  `decide`; T3 `fd_derives_known'` and `bd_derives_known'`; `simplify` leaves `fdKnown`
  and `bdKnown` as they are (`fd_simplify_known`, `bd_simplify_known`), so it is
  idempotent on the two computed formulas. The file builds in about 7 seconds (6 before).
  Stop for the owner's review; reviewed, continue.
* `v4.292`: unit 3, the textbook style in `Formula/Print` (`renderTextbook`,
  `renderEquationTextbook`). T4 is checked by `#guard` on the two textbook expressions,
  which T1 and T2 prove to be the simplified formulas: `Σ_m P(m | x) Σ_{x'} P(y | x', m)
  P(x')` and `Σ_z P(y | x, z) P(z)`. Further `#guard` lines check the parentheses of a sum
  as a left factor and of ratios. A sum reaches to the end of its group, so the left
  factor of a product is in parentheses unless it is a `prob` term or `1`.
* `v4.293`: unit 4, the tool. The generated file imports `Formula/Simplify` as well, and
  the tool prints `idFormulaS` or `idcFormulaS` with `renderEquationTextbook`; `--raw`
  prints `idFormula` or `idcFormula` with `renderEquation`, as before. The certificates
  are about the formula printed. Checked on the front-door, back-door and bow examples and
  on the two IDC queries of `examples/frontdoor.txt`, with and without `--raw`: all ten
  certificates check. The IDC formulas still have their denominator, for example
  `P(y | m, do(x)) = (Σ_{x'} P(y | x', m) P(x')) / (Σ_{y'} Σ_{x'} P(y' | x', m) P(x'))`;
  unit 5 removes it.
* `v4.294`: unit 5, the IDC denominator. S8 (`pushSum`, `sumPush`) pushes a sum inward
  only when that removes it everywhere; otherwise the sum stays, so T1 and T2 still hold.
  One step was added to the plan: **S9** `(a · b) / b → a` (and `(b · a) / b → a`) for a
  `Positive` divisor `b` (`cancelNode`). It is the existing constructor
  `mul_div_cancel`, not the common-factor candidate of the section on constructors, and
  it is needed for `P(y | x, do(m))`, whose formula becomes `(P(y | m, x) P(x)) / P(x)`
  after S8. S9 compares expressions, so `DoCalc.Expr.beq` and the `DecidableEq` instance
  moved from `Formula/Print` to `Formula/Simplify`, and `Print` imports `Simplify`. T5:
  `P(y | m, do(x))` simplifies to `Σ_x P(y | x, m) P(x)` and `P(y | x, do(m))` to
  `P(y | m, x)` (`fd_idc_simplified`, `fd_idc_x_simplified`), both derivable from the
  conditional effect (`fd_idc_derives`, `fd_idc_x_derives`). The tool prints them; all
  ten certificates of the examples check. The phase is done.
