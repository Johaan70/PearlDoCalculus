/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Formula.Conditional

/-!
# Simplifying an expression by proved steps

`Formula.idFormula` and `Formula.idcFormula` compute Tian's product of ratios of sums of
`P(O)`, with empty sums and factors `1` left in place. This file simplifies such an
expression (`docs/design-simplify.md`, unit 1). **Every step is a derivation**: the
simplified expression is derivable from the original one, so it stays derivable from the
query (`Formula.idFormulaS_derives`, `Formula.idcFormulaS_derives`).

`simplify U e` works bottom-up: it simplifies the children of a node and then rewrites the
node once, by the first step that applies.

* **S1** `Σ_∅ e → e` (`sum_empty`).
* **S2** `e · 1 → e` and `1 · e → e` (`one_mul`, `mul_comm`).
* **S3** `e / 1 → e` (`mul_div_cancel` with the divisor `one`).
* **S4** `Σ_W P(Y | Z, do X) → P(Y ∖ W | Z, do X)` for `W ⊆ Y` disjoint from `Z ∪ X`
  (`marg`, backwards).
* **S5** `P(∅ | Z, do X) → 1` for `Z ∪ X` observed (`Derives.prob_empty`, from
  `DoCalc/MaxVertex`: the chain rule and `mul_div_cancel`).
* **S6** `P(A | Z, do X) / P(B | Z, do X) → P(A ∖ B | B ∪ Z, do X)` for `B ⊆ A` and
  `B ∪ Z ∪ X` observed: a ratio is a conditional (`chain`, `mul_div_cancel`).
* **S7** a factor that is a sum moves after the factors that are not, in a right-nested
  product (`mul_comm`, `mul_assoc`; `insertSum`).

The function tests each side condition itself, so `simplify_derives` holds for every
expression, with no hypothesis. None of the steps uses the graph: the theorem holds in
every DAG. A sum over variables that its body does not read is never removed: it counts
the values of those variables and is not `1`.

**Main results.** `Formula.simplify`, `Formula.simplify_derives`,
`Formula.simplify_doFree`, `Formula.simplify_vars`, `Formula.idFormulaS`,
`Formula.idFormulaS_derives`, `Formula.idcFormulaS`, `Formula.idcFormulaS_derives`, and the
derived step `DoCalc.Derives.div_one`.
-/

@[expose] public section

open PearlDoCalculus DAG DoCalculus DoCalc IdAlgo

namespace DoCalc.Derives

variable {V : Type*} [DecidableEq V] [Fintype V] {G : DAG V} {U : Finset V}

/-- **Division by one** (step S3): `e / 1 = e`. -/
lemma div_one (e : Expr V) : Derives G U (.div e .one) e :=
  (div (mul_one e).symm (refl _)).trans (mul_div_cancel e .one trivial)

end DoCalc.Derives

namespace Formula

variable {V : Type*} [DecidableEq V] [Fintype V]

/-! ## The steps at one node -/

/-- Whether an expression is a sum. -/
def isSum : Expr V → Bool
  | .sum _ _ => true
  | _ => false

/-- A `prob` term, with step S5: `P(∅ | Z, do X)` is `1` when `Z ∪ X` is observed. -/
def probNode (U Y Z X : Finset V) : Expr V :=
  if Y = ∅ ∧ Z ∪ X ⊆ Uᶜ then .one else .prob Y Z X

/-- A sum `Σ_S e` whose body `e` is simplified: steps S4 and S1. -/
def sumNode (U S : Finset V) : Expr V → Expr V
  | .prob Y Z X =>
    if S ⊆ Y ∧ Disjoint S (Z ∪ X) then probNode U (Y \ S) Z X else .sum S (.prob Y Z X)
  | e => if S = ∅ then e else .sum S e

/-- A quotient of simplified expressions: steps S3 and S6. -/
def divNode (U : Finset V) (a : Expr V) : Expr V → Expr V
  | .one => a
  | .prob B Z' X' =>
    match a with
    | .prob A Z X =>
      if Z' = Z ∧ X' = X ∧ B ⊆ A ∧ B ∪ Z ∪ X ⊆ Uᶜ then probNode U (A \ B) (B ∪ Z) X
      else .div a (.prob B Z' X')
    | _ => .div a (.prob B Z' X')
  | b => .div a b

/-- Step S7: put the sum `s` into the right-nested product `b`, after the factors of `b`
that are not sums. -/
def insertSum (s : Expr V) : Expr V → Expr V
  | .mul p r => if isSum p then .mul s (.mul p r) else .mul p (insertSum s r)
  | .sum S e => .mul s (.sum S e)
  | p => .mul p s

/-- A product of simplified expressions: steps S2 and S7. -/
def mulNode : Expr V → Expr V → Expr V
  | .one, b => b
  | .sum S e, .one => .sum S e
  | .sum S e, b => insertSum (.sum S e) b
  | a, .one => a
  | a, b => .mul a b

/-- **The simplification**, bottom-up: the children first, then one step at the node. -/
def simplify (U : Finset V) : Expr V → Expr V
  | .prob Y Z X => probNode U Y Z X
  | .one => .one
  | .mul a b => mulNode (simplify U a) (simplify U b)
  | .div a b => divNode U (simplify U a) (simplify U b)
  | .sum S e => sumNode U S (simplify U e)

/-! ## Each step is a derivation -/

variable {G : DAG V} {U : Finset V}

lemma probNode_derives (Y Z X : Finset V) : Derives G U (.prob Y Z X) (probNode U Y Z X) := by
  unfold probNode
  split_ifs with h
  · obtain ⟨rfl, hO⟩ := h
    exact Derives.prob_empty Z X hO
  · exact Derives.refl _

lemma sumNode_derives (S : Finset V) (e : Expr V) :
    Derives G U (.sum S e) (sumNode U S e) := by
  cases e with
  | prob Y Z X =>
    dsimp only [sumNode]
    split_ifs with h
    · obtain ⟨hSY, hS⟩ := h
      have hd : Disjoint S (Y \ S ∪ Z ∪ X) := by
        rw [Finset.union_assoc]
        exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_sdiff, hS⟩
      have hm := Derives.marg (G := G) (U := U) (Y \ S) Z X S hd
      rw [Finset.sdiff_union_of_subset hSY] at hm
      exact hm.symm.trans (probNode_derives _ _ _)
    · exact Derives.refl _
  | one | mul _ _ | div _ _ | sum _ _ =>
    dsimp only [sumNode]
    split_ifs with h
    · subst h; exact Derives.sum_empty _
    · exact Derives.refl _

lemma divNode_derives (a b : Expr V) : Derives G U (.div a b) (divNode U a b) := by
  cases b with
  | one => exact Derives.div_one a
  | prob B Z' X' =>
    cases a with
    | prob A Z X =>
      dsimp only [divNode]
      split_ifs with h
      · obtain ⟨hZ, hX, hBA, hO⟩ := h
        subst hZ hX
        have hc := Derives.chain (G := G) (U := U) (A \ B) B Z' X'
        rw [Finset.sdiff_union_of_subset hBA] at hc
        exact (Derives.div hc (Derives.refl _)).trans
          ((Derives.mul_div_cancel _ _ (by simpa using hO)).trans (probNode_derives _ _ _))
      · exact Derives.refl _
    | one | mul _ _ | div _ _ | sum _ _ => exact Derives.refl _
  | mul _ _ | div _ _ | sum _ _ => exact Derives.refl _

lemma insertSum_derives (s b : Expr V) : Derives G U (.mul s b) (insertSum s b) := by
  induction b with
  | mul p r _ ihr =>
    simp only [insertSum]
    split_ifs
    · exact Derives.refl _
    · -- `s · (p · r) = (s · p) · r = (p · s) · r = p · (s · r)`
      exact (Derives.mul_assoc s p r).symm.trans <|
        (Derives.mul (Derives.mul_comm s p) (Derives.refl r)).trans <|
        (Derives.mul_assoc p s r).trans (Derives.mul (Derives.refl p) ihr)
  | sum S e _ => exact Derives.refl _
  | prob | one | div => exact Derives.mul_comm _ _

lemma mulNode_derives (a b : Expr V) : Derives G U (.mul a b) (mulNode a b) := by
  unfold mulNode
  split
  · exact Derives.one_mul _
  · exact Derives.mul_one _
  · exact insertSum_derives _ _
  · exact Derives.mul_one _
  · exact Derives.refl _

/-- **The simplified expression is derivable** from the original one, in every DAG. -/
theorem simplify_derives (G : DAG V) (U : Finset V) (e : Expr V) :
    Derives G U e (simplify U e) := by
  induction e with
  | prob Y Z X => exact probNode_derives Y Z X
  | one => exact Derives.refl _
  | mul a b iha ihb => exact (Derives.mul iha ihb).trans (mulNode_derives _ _)
  | div a b iha ihb => exact (Derives.div iha ihb).trans (divNode_derives _ _)
  | sum S e ih => exact (Derives.sum S ih).trans (sumNode_derives _ _)

/-! ## No `do` is added, and no variable -/

lemma probNode_doFree {Y Z X : Finset V} (h : X = ∅) : (probNode U Y Z X).DoFree := by
  unfold probNode; split_ifs <;> simp [h]

lemma sumNode_doFree (S : Finset V) {e : Expr V} (h : e.DoFree) : (sumNode U S e).DoFree := by
  cases e with
  | prob Y Z X =>
    dsimp only [sumNode]; split_ifs
    · exact probNode_doFree h
    · exact h
  | one | mul _ _ | div _ _ | sum _ _ =>
    dsimp only [sumNode]; split_ifs
    · exact h
    · exact h

lemma divNode_doFree {a b : Expr V} (ha : a.DoFree) (hb : b.DoFree) :
    (divNode U a b).DoFree := by
  cases b with
  | one => exact ha
  | prob B Z' X' =>
    cases a with
    | prob A Z X =>
      dsimp only [divNode]; split_ifs
      · exact probNode_doFree ha
      · exact ⟨ha, hb⟩
    | one | mul _ _ | div _ _ | sum _ _ => exact ⟨ha, hb⟩
  | mul _ _ | div _ _ | sum _ _ => exact ⟨ha, hb⟩

omit [DecidableEq V] [Fintype V] in
lemma insertSum_doFree {s b : Expr V} (hs : s.DoFree) (hb : b.DoFree) :
    (insertSum s b).DoFree := by
  induction b with
  | mul p r _ ihr =>
    simp only [insertSum]; split_ifs
    · exact ⟨hs, hb⟩
    · exact ⟨hb.1, ihr hb.2⟩
  | sum S e _ => exact ⟨hs, hb⟩
  | prob | one | div => exact ⟨hb, hs⟩

omit [DecidableEq V] [Fintype V] in
lemma mulNode_doFree {a b : Expr V} (ha : a.DoFree) (hb : b.DoFree) : (mulNode a b).DoFree := by
  unfold mulNode
  split
  · exact hb
  · exact ha
  · exact insertSum_doFree ha hb
  · exact ha
  · exact ⟨ha, hb⟩

/-- **No `do` is added.** -/
theorem simplify_doFree (U : Finset V) {e : Expr V} (h : e.DoFree) : (simplify U e).DoFree := by
  induction e with
  | prob Y Z X => exact probNode_doFree h
  | one => trivial
  | mul a b iha ihb => exact mulNode_doFree (iha h.1) (ihb h.2)
  | div a b iha ihb => exact divNode_doFree (iha h.1) (ihb h.2)
  | sum S e ih => exact sumNode_doFree S (ih h)

lemma probNode_vars (Y Z X : Finset V) : (probNode U Y Z X).vars ⊆ Y ∪ Z ∪ X := by
  unfold probNode; split_ifs <;> simp

lemma sumNode_vars (S : Finset V) (e : Expr V) : (sumNode U S e).vars ⊆ S ∪ e.vars := by
  cases e with
  | prob Y Z X =>
    dsimp only [sumNode]; split_ifs
    · refine (probNode_vars _ _ _).trans ?_
      intro v hv
      simp only [Finset.mem_union, Finset.mem_sdiff, Expr.vars] at hv ⊢
      tauto
    · exact Finset.Subset.refl _
  | one | mul _ _ | div _ _ | sum _ _ =>
    dsimp only [sumNode]; split_ifs
    · exact Finset.subset_union_right
    · exact Finset.Subset.refl _

lemma divNode_vars (a b : Expr V) : (divNode U a b).vars ⊆ a.vars ∪ b.vars := by
  cases b with
  | one => exact Finset.subset_union_left
  | prob B Z' X' =>
    cases a with
    | prob A Z X =>
      dsimp only [divNode]; split_ifs with h
      · obtain ⟨hZ, hX, -, -⟩ := h
        subst hZ hX
        refine (probNode_vars _ _ _).trans ?_
        intro v hv
        simp only [Finset.mem_union, Finset.mem_sdiff, Expr.vars] at hv ⊢
        tauto
      · exact Finset.Subset.refl _
    | one | mul _ _ | div _ _ | sum _ _ => exact Finset.Subset.refl _
  | mul _ _ | div _ _ | sum _ _ => exact Finset.Subset.refl _

omit [Fintype V] in
lemma insertSum_vars (s b : Expr V) : (insertSum s b).vars ⊆ s.vars ∪ b.vars := by
  induction b with
  | mul p r _ ihr =>
    simp only [insertSum]; split_ifs
    · exact Finset.Subset.refl _
    · intro v hv
      have := @ihr v
      simp only [Finset.mem_union, Expr.vars] at hv this ⊢
      tauto
  | sum S e _ => exact Finset.Subset.refl _
  | prob | one | div => exact (Finset.union_comm _ _).subset

omit [Fintype V] in
lemma mulNode_vars (a b : Expr V) : (mulNode a b).vars ⊆ a.vars ∪ b.vars := by
  unfold mulNode
  split
  · exact Finset.subset_union_right
  · exact Finset.subset_union_left
  · exact insertSum_vars _ _
  · exact Finset.subset_union_left
  · exact Finset.Subset.refl _

/-- **No variable is added.** -/
theorem simplify_vars (U : Finset V) (e : Expr V) : (simplify U e).vars ⊆ e.vars := by
  induction e with
  | prob Y Z X => exact probNode_vars Y Z X
  | one => exact Finset.Subset.refl _
  | mul a b iha ihb => exact (mulNode_vars _ _).trans (Finset.union_subset_union iha ihb)
  | div a b iha ihb => exact (divNode_vars _ _).trans (Finset.union_subset_union iha ihb)
  | sum S e ih =>
    exact (sumNode_vars _ _).trans (Finset.union_subset_union (Finset.Subset.refl S) ih)

/-! ## The simplified formulas -/

variable [LinearOrder V]

/-- The formula for `P(Y | do(X))`, simplified. -/
def idFormulaS (G : DAG V) (U X Y : Finset V) : Expr V := simplify U (idFormula G U X Y)

/-- The formula for `P(Y | do(X), W)`, simplified. -/
def idcFormulaS (G : DAG V) (U X Y W : Finset V) : Expr V := simplify U (idcFormula G U X Y W)

/-- **The simplified formula is derivable.** Under the hypotheses of
`Formula.idFormula_derives`: if the ID check says yes, then `P(Y | do(X))` derives
`idFormulaS G U X Y`, an expression without `do` that mentions only observed variables. -/
theorem idFormulaS_derives (G : DAG V) (U X Y : Finset V)
    (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ)
    (hXY : ∀ y ∈ Y, y ∉ X) (h : idCheck G U X Y = true) :
    Derives G U (Expr.query Y X) (idFormulaS G U X Y) ∧
      (idFormulaS G U X Y).DoFree ∧ (idFormulaS G U X Y).vars ⊆ Uᶜ := by
  obtain ⟨hd, hf, hv⟩ := idFormula_derives G U X Y hroot hXO hY hXY h
  exact ⟨hd.trans (simplify_derives G U _), simplify_doFree U hf,
    (simplify_vars U _).trans hv⟩

/-- **The simplified conditional formula is derivable.** Under the hypotheses of
`Formula.idcFormula_derives`: if the IDC check says yes, then `P(Y | do(X), W)` derives
`idcFormulaS G U X Y W`, an expression without `do` that mentions only observed
variables. -/
theorem idcFormulaS_derives (G : DAG V) (U X Y W : Finset V)
    (hroot : ∀ u ∈ U, ∀ w, ¬ G.edge w u) (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ) (hWO : W ⊆ Uᶜ)
    (hYX : Disjoint Y X) (hYW : Disjoint Y W) (hXW : Disjoint X W)
    (h : Computable.idcCheckC G U X Y W = true) :
    Derives G U (.prob Y W X) (idcFormulaS G U X Y W) ∧
      (idcFormulaS G U X Y W).DoFree ∧ (idcFormulaS G U X Y W).vars ⊆ Uᶜ := by
  obtain ⟨hd, hf, hv⟩ := idcFormula_derives G U X Y W hroot hXO hY hWO hYX hYW hXW h
  exact ⟨hd.trans (simplify_derives G U _), simplify_doFree U hf,
    (simplify_vars U _).trans hv⟩

end Formula
