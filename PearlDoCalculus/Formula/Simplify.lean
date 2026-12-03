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
* **S8** a sum is pushed inward, past factors that do not read its variables and past
  sums over disjoint sets, down to `prob` terms that S4 removes it from (`sum_mul`,
  `sum_comm`, `mul_comm`; `pushSum`). It is applied only when it removes the sum
  everywhere; otherwise nothing changes. This is what turns the denominator `Σ_Y e` of
  `Formula.idcFormula` into `1` or into a factor of `e`.
* **S9** `(a · b) / b → a` and `(b · a) / b → a`, for a `Positive` divisor `b`
  (`mul_div_cancel`, `mul_comm`; `cancelNode`). Comparing `b` with a factor needs the
  decidable equality of expressions, `DoCalc.Expr.beq`, which is in this file.

The function tests each side condition itself, so `simplify_derives` holds for every
expression, with no hypothesis. None of the steps uses the graph: the theorem holds in
every DAG. A sum over variables that its body does not read is never removed: it counts
the values of those variables and is not `1`.

**Main results.** `Formula.simplify`, `Formula.simplify_derives`,
`Formula.simplify_doFree`, `Formula.simplify_vars`, `Formula.idFormulaS`,
`Formula.idFormulaS_derives`, `Formula.idcFormulaS`, `Formula.idcFormulaS_derives`, and the
derived step `DoCalc.Derives.div_one`; `DoCalc.Expr.beq`, `DoCalc.Expr.beq_iff_eq` and the
instance `DecidableEq (DoCalc.Expr V)`, moved here from `Formula/Print`.
-/

@[expose] public section

open PearlDoCalculus DAG DoCalculus DoCalc IdAlgo

namespace DoCalc.Derives

variable {V : Type*} [DecidableEq V] [Fintype V] {G : DAG V} {U : Finset V}

/-- **Division by one** (step S3): `e / 1 = e`. -/
lemma div_one (e : Expr V) : Derives G U (.div e .one) e :=
  (div (mul_one e).symm (refl _)).trans (mul_div_cancel e .one trivial)

end DoCalc.Derives

namespace DoCalc.Expr

/-! ## Comparing expressions

A derived `DecidableEq (Expr V)` gets stuck in the kernel on the casts of its `Finset`
cases, so `beq` is a Boolean equality by structural recursion, and the instance is
`decidable_of_iff` of `beq_iff_eq`. Step S9 and the certificates of `lake exe idcheck`
use it. -/

variable {V : Type*} [DecidableEq V]

/-- Boolean equality of expressions, by structural recursion. -/
def beq : Expr V → Expr V → Bool
  | .prob Y Z X, .prob Y' Z' X' => decide (Y = Y') && decide (Z = Z') && decide (X = X')
  | .one, .one => true
  | .mul a b, .mul a' b' => beq a a' && beq b b'
  | .div a b, .div a' b' => beq a a' && beq b b'
  | .sum S a, .sum S' a' => decide (S = S') && beq a a'
  | _, _ => false

/-- `beq` decides equality. -/
theorem beq_iff_eq {a b : Expr V} : a.beq b = true ↔ a = b := by
  induction a generalizing b with
  | prob Y Z X => cases b <;> simp [beq, and_assoc]
  | one => cases b <;> simp [beq]
  | mul a₁ a₂ ih₁ ih₂ => cases b <;> simp [beq, ih₁, ih₂]
  | div a₁ a₂ ih₁ ih₂ => cases b <;> simp [beq, ih₁, ih₂]
  | sum S a ih => cases b <;> simp [beq, ih]

/-- Equality of expressions is decidable, in a form that the kernel evaluates. -/
instance : DecidableEq (Expr V) := fun _ _ => decidable_of_iff _ beq_iff_eq

end DoCalc.Expr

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

/-- Whether `e` is `Positive`, as a Boolean (`positive_of_isPositive`). -/
def isPositive (U : Finset V) : Expr V → Bool
  | .prob Y Z X => decide (Y ∪ Z ∪ X ⊆ Uᶜ)
  | .one => true
  | .mul a b => isPositive U a && isPositive U b
  | .div a b => isPositive U a && isPositive U b
  | .sum _ e => isPositive U e

/-- Step S8: push the sum over `S` into the simplified expression `e`. `some r` when the
sum is removed everywhere by S4, `none` otherwise. -/
def pushSum (U S : Finset V) : Expr V → Option (Expr V)
  | .prob Y Z X => if S ⊆ Y ∧ Disjoint S (Z ∪ X) then some (probNode U (Y \ S) Z X) else none
  | .sum T e => if Disjoint S T then (pushSum U S e).map (sumNode U T) else none
  | .mul a b =>
    if Disjoint S a.free then (pushSum U S b).map (mulNode a)
    else if Disjoint S b.free then (pushSum U S a).map (fun r => mulNode r b)
    else none
  | .one => none
  | .div _ _ => none

/-- A sum `Σ_S e` whose body `e` is simplified: step S1, then S8 (which includes S4) when
it removes the sum. -/
def sumPush (U S : Finset V) (e : Expr V) : Expr V :=
  if S = ∅ then e else (pushSum U S e).getD (.sum S e)

/-- A quotient of simplified expressions: step S9, then S3 and S6. -/
def cancelNode (U : Finset V) (a b : Expr V) : Expr V :=
  match a with
  | .mul a₁ a₂ =>
    if isPositive U b = true ∧ a₂ = b then a₁
    else if isPositive U b = true ∧ a₁ = b then a₂
    else divNode U (.mul a₁ a₂) b
  | a => divNode U a b

/-- **The simplification**, bottom-up: the children first, then one step at the node. -/
def simplify (U : Finset V) : Expr V → Expr V
  | .prob Y Z X => probNode U Y Z X
  | .one => .one
  | .mul a b => mulNode (simplify U a) (simplify U b)
  | .div a b => cancelNode U (simplify U a) (simplify U b)
  | .sum S e => sumPush U S (simplify U e)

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

lemma positive_of_isPositive {e : Expr V} (h : isPositive U e = true) : e.Positive U := by
  induction e with
  | prob Y Z X => simpa [isPositive] using h
  | one => trivial
  | mul a b iha ihb =>
    simp only [isPositive, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | div a b iha ihb =>
    simp only [isPositive, Bool.and_eq_true] at h
    exact ⟨iha h.1, ihb h.2⟩
  | sum S e ih => exact ih h

lemma pushSum_derives (S : Finset V) {e r : Expr V} (h : pushSum U S e = some r) :
    Derives G U (.sum S e) r := by
  induction e generalizing r with
  | prob Y Z X =>
    simp only [pushSum] at h
    split_ifs at h with hc
    obtain rfl := Option.some.inj h
    exact (sumNode_derives (G := G) (U := U) S (.prob Y Z X)).trans
      (by simp only [sumNode, if_pos hc]; exact Derives.refl _)
  | one => simp [pushSum] at h
  | div => simp [pushSum] at h
  | sum T e ih =>
    simp only [pushSum] at h
    split_ifs at h with hST
    obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.mp h
    exact (Derives.sum_comm S T e hST).trans
      ((Derives.sum T (ih h')).trans (sumNode_derives T r'))
  | mul a b iha ihb =>
    simp only [pushSum] at h
    split_ifs at h with h1 h2
    · obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.mp h
      exact (Derives.sum_mul S a b h1).trans
        ((Derives.mul (Derives.refl a) (ihb h')).trans (mulNode_derives a r'))
    · obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.mp h
      exact (Derives.sum S (Derives.mul_comm a b)).trans <|
        (Derives.sum_mul S b a h2).trans <|
        (Derives.mul (Derives.refl b) (iha h')).trans <|
        (Derives.mul_comm b r').trans (mulNode_derives r' b)

lemma sumPush_derives (S : Finset V) (e : Expr V) :
    Derives G U (.sum S e) (sumPush U S e) := by
  unfold sumPush
  split_ifs with hS
  · subst hS; exact Derives.sum_empty _
  · cases h : pushSum U S e with
    | none => exact Derives.refl _
    | some r => exact pushSum_derives S h

lemma cancelNode_derives (a b : Expr V) : Derives G U (.div a b) (cancelNode U a b) := by
  cases a with
  | mul a₁ a₂ =>
    simp only [cancelNode]
    split_ifs with h1 h2
    · obtain ⟨hp, rfl⟩ := h1
      exact Derives.mul_div_cancel a₁ a₂ (positive_of_isPositive hp)
    · obtain ⟨hp, rfl⟩ := h2
      exact (Derives.div (Derives.mul_comm a₁ a₂) (Derives.refl a₁)).trans
        (Derives.mul_div_cancel a₂ a₁ (positive_of_isPositive hp))
    · exact divNode_derives _ _
  | prob | one | div | sum => exact divNode_derives _ _

/-- **The simplified expression is derivable** from the original one, in every DAG. -/
theorem simplify_derives (G : DAG V) (U : Finset V) (e : Expr V) :
    Derives G U e (simplify U e) := by
  induction e with
  | prob Y Z X => exact probNode_derives Y Z X
  | one => exact Derives.refl _
  | mul a b iha ihb => exact (Derives.mul iha ihb).trans (mulNode_derives _ _)
  | div a b iha ihb => exact (Derives.div iha ihb).trans (cancelNode_derives _ _)
  | sum S e ih => exact (Derives.sum S ih).trans (sumPush_derives _ _)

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

lemma pushSum_doFree (S : Finset V) {e r : Expr V} (he : e.DoFree)
    (h : pushSum U S e = some r) : r.DoFree := by
  induction e generalizing r with
  | prob Y Z X =>
    simp only [pushSum] at h
    split_ifs at h
    obtain rfl := Option.some.inj h
    exact probNode_doFree he
  | one => simp [pushSum] at h
  | div => simp [pushSum] at h
  | sum T e ih =>
    simp only [pushSum] at h
    split_ifs at h
    obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.mp h
    exact sumNode_doFree T (ih he h')
  | mul a b iha ihb =>
    simp only [pushSum] at h
    split_ifs at h
    · obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.mp h
      exact mulNode_doFree he.1 (ihb he.2 h')
    · obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.mp h
      exact mulNode_doFree (iha he.1 h') he.2

lemma sumPush_doFree (S : Finset V) {e : Expr V} (h : e.DoFree) : (sumPush U S e).DoFree := by
  unfold sumPush
  split_ifs
  · exact h
  · cases hp : pushSum U S e with
    | none => exact h
    | some r => exact pushSum_doFree S h hp

lemma cancelNode_doFree {a b : Expr V} (ha : a.DoFree) (hb : b.DoFree) :
    (cancelNode U a b).DoFree := by
  cases a with
  | mul a₁ a₂ =>
    simp only [cancelNode]
    split_ifs
    · exact ha.1
    · exact ha.2
    · exact divNode_doFree ha hb
  | prob | one | div | sum => exact divNode_doFree (U := U) ha hb

/-- **No `do` is added.** -/
theorem simplify_doFree (U : Finset V) {e : Expr V} (h : e.DoFree) : (simplify U e).DoFree := by
  induction e with
  | prob Y Z X => exact probNode_doFree h
  | one => trivial
  | mul a b iha ihb => exact mulNode_doFree (iha h.1) (ihb h.2)
  | div a b iha ihb => exact cancelNode_doFree (iha h.1) (ihb h.2)
  | sum S e ih => exact sumPush_doFree S (ih h)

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

lemma pushSum_vars (S : Finset V) {e r : Expr V} (h : pushSum U S e = some r) :
    r.vars ⊆ S ∪ e.vars := by
  induction e generalizing r with
  | prob Y Z X =>
    simp only [pushSum] at h
    split_ifs at h with hc
    obtain rfl := Option.some.inj h
    have := sumNode_vars (U := U) S (.prob Y Z X)
    simp only [sumNode, if_pos hc] at this
    exact this
  | one => simp [pushSum] at h
  | div => simp [pushSum] at h
  | sum T e ih =>
    simp only [pushSum] at h
    split_ifs at h
    obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.mp h
    intro v hv
    have h1 := sumNode_vars T r' hv
    simp only [Finset.mem_union, Expr.vars] at h1 ⊢
    rcases h1 with h1 | h1
    · exact Or.inr (Or.inl h1)
    · have h2 := ih h' h1
      simp only [Finset.mem_union] at h2
      tauto
  | mul a b iha ihb =>
    simp only [pushSum] at h
    split_ifs at h
    · obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.mp h
      intro v hv
      have h1 := mulNode_vars a r' hv
      simp only [Finset.mem_union, Expr.vars] at h1 ⊢
      rcases h1 with h1 | h1
      · exact Or.inr (Or.inl h1)
      · have h2 := ihb h' h1
        simp only [Finset.mem_union] at h2
        tauto
    · obtain ⟨r', h', rfl⟩ := Option.map_eq_some_iff.mp h
      intro v hv
      have h1 := mulNode_vars r' b hv
      simp only [Finset.mem_union, Expr.vars] at h1 ⊢
      rcases h1 with h1 | h1
      · have h2 := iha h' h1
        simp only [Finset.mem_union] at h2
        tauto
      · exact Or.inr (Or.inr h1)

lemma sumPush_vars (S : Finset V) (e : Expr V) : (sumPush U S e).vars ⊆ S ∪ e.vars := by
  unfold sumPush
  split_ifs
  · exact Finset.subset_union_right
  · cases hp : pushSum U S e with
    | none => exact Finset.Subset.refl _
    | some r => exact pushSum_vars S hp

lemma cancelNode_vars (a b : Expr V) : (cancelNode U a b).vars ⊆ a.vars ∪ b.vars := by
  cases a with
  | mul a₁ a₂ =>
    simp only [cancelNode]
    split_ifs
    · intro v hv; simp only [Finset.mem_union, Expr.vars]; tauto
    · intro v hv; simp only [Finset.mem_union, Expr.vars]; tauto
    · exact divNode_vars _ _
  | prob | one | div | sum => exact divNode_vars (U := U) _ _

/-- **No variable is added.** -/
theorem simplify_vars (U : Finset V) (e : Expr V) : (simplify U e).vars ⊆ e.vars := by
  induction e with
  | prob Y Z X => exact probNode_vars Y Z X
  | one => exact Finset.Subset.refl _
  | mul a b iha ihb => exact (mulNode_vars _ _).trans (Finset.union_subset_union iha ihb)
  | div a b iha ihb => exact (cancelNode_vars _ _).trans (Finset.union_subset_union iha ihb)
  | sum S e ih =>
    exact (sumPush_vars _ _).trans (Finset.union_subset_union (Finset.Subset.refl S) ih)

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
