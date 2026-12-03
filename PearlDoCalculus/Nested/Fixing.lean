/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.ADMG.Defs
public import PearlDoCalculus.Computable.Reach

/-!
# Fixing in an ADMG

The graph side of the nested Markov model (Richardson, Evans, Robins and Shpitser 2023;
`docs/design-phase3.md`, item 1).

**Fixing a set.** Fixing a vertex `r` makes it a fixed (non-random) vertex and removes
every edge with an arrowhead at `r`: the directed edges into `r` and the arcs at `r`. The
graph after fixing a set `W` depends only on `W`, so it is one definition, `fixG A W`, and
fixing twice is fixing the union (`fixG_fixG`). A conditional ADMG of the source, with
random vertices `V` and fixed vertices `W`, is an ADMG `A` with `A.fixG W = A`
(`fixG_self`); no separate structure is needed.

**Fixable vertices.** `r` is fixable after `W` when it is not fixed and no other vertex
is both a descendant of `r` and in the district of `r` in `A.fixG W`. Descendants and
districts are computed as closures (`Computable.reachSet`), so fixability is decidable
and concrete graphs are checked by `decide`.

**Sequences.** `ValidSeq A W l`: each vertex of `l` is fixable after `W` and the vertices
before it. `Reachable A R`: some valid sequence from `∅` fixes exactly `Rᶜ`. A set is
`Intrinsic` when it is reachable and is one district of the graph it reaches.

**The two facts the theory runs on.**
* Fixability is antitone in the fixed set (`fixable_mono`): fixing more vertices only
  removes edges, so descendants and districts shrink. This is the source's
  `lem:no-backtracking` and `prop:sub` in one.
* Every district has a fixable vertex below any of its members (`exists_fixable`,
  `prop:exists-fixable-descendant`): the member of `desc v ∩ dis v` of largest rank.

**Main definitions.** `ADMG.fixG`, `ADMG.desc`, `ADMG.dis`, `ADMG.paSet`, `ADMG.mb`,
`ADMG.Fixable`, `ADMG.ValidSeq`, `ADMG.Reachable`, `ADMG.Intrinsic`.

**Main results.** `ADMG.fixG_fixG`, `ADMG.fixG_self`, `ADMG.fixable_mono`,
`ADMG.exists_fixable`.
-/

@[expose] public section

namespace PearlDoCalculus.ADMG

variable {O : Type*} [DecidableEq O] [Fintype O]

/-- **Fixing a set `W`** (the source's φ_W on graphs): the directed edges into `W` and the
arcs at `W` are removed. -/
def fixG (A : ADMG O) (W : Finset O) : ADMG O where
  dir a b := A.dir a b ∧ b ∉ W
  decDir := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  bi a b := A.bi a b ∧ a ∉ W ∧ b ∉ W
  decBi := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  bi_symm := fun a b h => ⟨A.bi_symm a b h.1, h.2.2, h.2.1⟩
  bi_irrefl := fun a h => A.bi_irrefl a h.1
  rank := A.rank
  rank_strict_mono := fun a b h => A.rank_strict_mono a b h.1

variable (A : ADMG O)

/-- Fixing twice is fixing the union. -/
theorem fixG_fixG (W W' : Finset O) : (A.fixG W).fixG W' = A.fixG (W ∪ W') := by
  refine ADMG.ext (fun a b => ?_) (fun a b => ?_) (fun _ => rfl)
  · show (A.dir a b ∧ b ∉ W) ∧ b ∉ W' ↔ A.dir a b ∧ b ∉ W ∪ W'
    simp only [Finset.mem_union, not_or]
    tauto
  · show (A.bi a b ∧ a ∉ W ∧ b ∉ W) ∧ a ∉ W' ∧ b ∉ W' ↔
      A.bi a b ∧ a ∉ W ∪ W' ∧ b ∉ W ∪ W'
    simp only [Finset.mem_union, not_or]
    tauto

/-- Fixing nothing changes nothing. -/
theorem fixG_empty : A.fixG ∅ = A :=
  ADMG.ext (fun _ b => ⟨fun h => h.1, fun h => ⟨h, Finset.notMem_empty b⟩⟩)
    (fun a b => ⟨fun h => h.1, fun h => ⟨h, Finset.notMem_empty a, Finset.notMem_empty b⟩⟩)
    (fun _ => rfl)

/-- **A conditional ADMG is its own fixing**: if no edge enters `W` and no arc touches
`W`, fixing `W` changes nothing. -/
theorem fixG_self (W : Finset O) (h1 : ∀ a w, w ∈ W → ¬ A.dir a w)
    (h2 : ∀ a w, w ∈ W → ¬ A.bi a w) : A.fixG W = A :=
  ADMG.ext (fun a b => ⟨fun h => h.1, fun h => ⟨h, fun hb => h1 a b hb h⟩⟩)
    (fun a b => ⟨fun h => h.1, fun h =>
      ⟨h, fun ha => h2 b a ha (A.bi_symm a b h), fun hb => h2 a b hb h⟩⟩)
    (fun _ => rfl)

/-! ## Descendants, districts, parents, Markov blanket -/

/-- The descendants of `v`, `v` included. -/
def desc (v : O) : Finset O := Computable.reachSet A.dir {v}

/-- The district of `v`: the vertices joined to `v` by a path of arcs, `v` included. -/
def dis (v : O) : Finset O := Computable.reachSet A.bi {v}

/-- The parents of the members of `S`. -/
def paSet (S : Finset O) : Finset O := Finset.univ.filter (fun a => ∃ b ∈ S, A.dir a b)

/-- **The Markov blanket** of `r` after fixing `W` (the source's eq. `mb2`):
`pa(dis(r)) ∪ (dis(r) ∖ {r})` in `A.fixG W`. -/
def mb (W : Finset O) (r : O) : Finset O :=
  (A.fixG W).paSet ((A.fixG W).dis r) ∪ ((A.fixG W).dis r).erase r

variable {A}

theorem mem_desc {v w : O} : w ∈ A.desc v ↔ Relation.ReflTransGen A.dir v w := by
  unfold desc
  rw [Computable.mem_reachSet]
  simp

theorem mem_dis {v w : O} : w ∈ A.dis v ↔ Relation.ReflTransGen A.bi v w := by
  unfold dis
  rw [Computable.mem_reachSet]
  simp

theorem mem_paSet {S : Finset O} {a : O} : a ∈ A.paSet S ↔ ∃ b ∈ S, A.dir a b := by
  simp [paSet]

theorem self_mem_desc (v : O) : v ∈ A.desc v := mem_desc.mpr .refl

theorem self_mem_dis (v : O) : v ∈ A.dis v := mem_dis.mpr .refl

theorem desc_trans {u v w : O} (h1 : v ∈ A.desc u) (h2 : w ∈ A.desc v) : w ∈ A.desc u :=
  mem_desc.mpr ((mem_desc.mp h1).trans (mem_desc.mp h2))

theorem dis_trans {u v w : O} (h1 : v ∈ A.dis u) (h2 : w ∈ A.dis v) : w ∈ A.dis u :=
  mem_dis.mpr ((mem_dis.mp h1).trans (mem_dis.mp h2))

theorem dis_symm {v w : O} (h : w ∈ A.dis v) : v ∈ A.dis w := by
  have key : ∀ {x y : O}, Relation.ReflTransGen A.bi x y → Relation.ReflTransGen A.bi y x := by
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | tail _ hst ih => exact Relation.ReflTransGen.head (A.bi_symm _ _ hst) ih
  exact mem_dis.mpr (key (mem_dis.mp h))

/-- Two members of a district have the same district. -/
theorem dis_eq_of_mem {v w : O} (h : w ∈ A.dis v) : A.dis w = A.dis v :=
  Finset.Subset.antisymm (fun _ hx => dis_trans h hx) (fun _ hx => dis_trans (dis_symm h) hx)

/-- The rank does not decrease along descendants. -/
theorem rank_le_of_mem_desc {v w : O} (h : w ∈ A.desc v) : A.rank v ≤ A.rank w := by
  have h' := mem_desc.mp h
  clear h
  induction h' with
  | refl => exact le_rfl
  | tail _ hst ih => exact ih.trans (A.rank_strict_mono _ _ hst).le

/-- A descendant of `v` whose rank is at most that of `v` is `v`. -/
theorem eq_of_mem_desc_rank {v w : O} (h : w ∈ A.desc v) (hr : A.rank w ≤ A.rank v) :
    w = v := by
  rcases Relation.ReflTransGen.cases_head (mem_desc.mp h) with rfl | ⟨c, hvc, hcw⟩
  · rfl
  · have h1 := A.rank_strict_mono v c hvc
    have h2 := rank_le_of_mem_desc (mem_desc.mpr hcw)
    omega

/-! ## Fixing shrinks descendants and districts -/

omit [DecidableEq O] [Fintype O] in
private theorem rtg_mono {r p : O → O → Prop} (h : ∀ a b, r a b → p a b) {x y : O}
    (hxy : Relation.ReflTransGen r x y) : Relation.ReflTransGen p x y := by
  induction hxy with
  | refl => exact .refl
  | tail _ hst ih => exact ih.tail (h _ _ hst)

theorem fixG_dir {W : Finset O} {a b : O} : (A.fixG W).dir a b ↔ A.dir a b ∧ b ∉ W :=
  Iff.rfl

theorem fixG_bi {W : Finset O} {a b : O} :
    (A.fixG W).bi a b ↔ A.bi a b ∧ a ∉ W ∧ b ∉ W :=
  Iff.rfl

theorem desc_fixG_mono {W W' : Finset O} (h : W ⊆ W') (v : O) :
    (A.fixG W').desc v ⊆ (A.fixG W).desc v := fun _ hw =>
  mem_desc.mpr (rtg_mono (fun _ _ hab => ⟨hab.1, fun hb => hab.2 (h hb)⟩)
    (mem_desc.mp hw))

theorem dis_fixG_mono {W W' : Finset O} (h : W ⊆ W') (v : O) :
    (A.fixG W').dis v ⊆ (A.fixG W).dis v := fun _ hw =>
  mem_dis.mpr (rtg_mono (fun _ _ hab =>
    ⟨hab.1, fun ha => hab.2.1 (h ha), fun hb => hab.2.2 (h hb)⟩) (mem_dis.mp hw))

/-- The district of a random vertex has no fixed vertex. -/
theorem notMem_of_mem_dis_fixG {W : Finset O} {v w : O} (hv : v ∉ W)
    (h : w ∈ (A.fixG W).dis v) : w ∉ W := by
  induction mem_dis.mp h with
  | refl => exact hv
  | tail _ hst _ => exact hst.2.2

/-! ## Fixable vertices -/

variable (A)

/-- **`r` is fixable after `W`** (the source's `F(G)`): `r` is random, and no other vertex
is both a descendant of `r` and in the district of `r` in `A.fixG W`. -/
def Fixable (W : Finset O) (r : O) : Prop :=
  r ∉ W ∧ (A.fixG W).desc r ∩ (A.fixG W).dis r = {r}

instance (W : Finset O) : DecidablePred (A.Fixable W) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

variable {A}

/-- Fixable means: every descendant in the district is `r` itself. -/
theorem fixable_iff {W : Finset O} {r : O} :
    A.Fixable W r ↔ r ∉ W ∧ ∀ t ∈ (A.fixG W).desc r, t ∈ (A.fixG W).dis r → t = r := by
  unfold Fixable
  refine and_congr Iff.rfl ⟨fun h t ht ht' => ?_, fun h => ?_⟩
  · have : t ∈ (A.fixG W).desc r ∩ (A.fixG W).dis r := Finset.mem_inter.mpr ⟨ht, ht'⟩
    rw [h] at this
    exact Finset.mem_singleton.mp this
  · ext t
    simp only [Finset.mem_inter, Finset.mem_singleton]
    refine ⟨fun ⟨ht, ht'⟩ => h t ht ht', fun ht => ?_⟩
    subst ht
    exact ⟨self_mem_desc t, self_mem_dis t⟩

/-- **Fixability is antitone in the fixed set** (the source's `lem:no-backtracking` and
`prop:sub`): a vertex fixable after `W` stays fixable after any larger `W'` that does not
contain it. -/
theorem fixable_mono {W W' : Finset O} (h : W ⊆ W') {r : O} (hr : r ∉ W')
    (hf : A.Fixable W r) : A.Fixable W' r := by
  rw [fixable_iff] at hf ⊢
  exact ⟨hr, fun t ht ht' => hf.2 t (desc_fixG_mono h r ht) (dis_fixG_mono h r ht')⟩

/-- **Every district has a fixable vertex** below any of its members (the source's
`prop:exists-fixable-descendant`): the member of `desc v ∩ dis v` of largest rank. -/
theorem exists_fixable (W : Finset O) {v : O} (hv : v ∉ W) :
    ∃ r ∈ (A.fixG W).desc v ∩ (A.fixG W).dis v, A.Fixable W r := by
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image ((A.fixG W).desc v ∩ (A.fixG W).dis v)
    A.rank ⟨v, Finset.mem_inter.mpr ⟨self_mem_desc v, self_mem_dis v⟩⟩
  obtain ⟨hrd, hrdis⟩ := Finset.mem_inter.mp hr
  refine ⟨r, hr, fixable_iff.mpr ⟨notMem_of_mem_dis_fixG hv hrdis, fun t ht ht' => ?_⟩⟩
  have hle := hmax t (Finset.mem_inter.mpr ⟨desc_trans hrd ht, dis_trans hrdis ht'⟩)
  exact eq_of_mem_desc_rank (A := A.fixG W) ht hle

/-- In an ADMG without arcs every random vertex is fixable. -/
theorem fixable_of_noBi (hbi : ∀ a b, ¬ A.bi a b) {W : Finset O} {r : O} (hr : r ∉ W) :
    A.Fixable W r := by
  refine fixable_iff.mpr ⟨hr, fun t _ ht' => ?_⟩
  rcases Relation.ReflTransGen.cases_head (mem_dis.mp ht') with rfl | ⟨c, hrc, _⟩
  · rfl
  · exact absurd hrc.1 (hbi r c)

/-! ## Valid sequences, reachable and intrinsic sets -/

variable (A)

/-- **A valid fixing sequence** after `W`: each vertex is fixable after `W` and the
vertices before it. -/
def ValidSeq : Finset O → List O → Prop
  | _, [] => True
  | W, r :: l => A.Fixable W r ∧ ValidSeq (insert r W) l

instance decValidSeq : (W : Finset O) → (l : List O) → Decidable (A.ValidSeq W l)
  | _, [] => isTrue trivial
  | W, r :: l =>
    haveI := decValidSeq (insert r W) l
    inferInstanceAs (Decidable (A.Fixable W r ∧ A.ValidSeq (insert r W) l))

/-- **A reachable set** (the source's reachable CADMG `φ_{V∖R}(G)`): some valid sequence
fixes exactly the vertices outside `R`. -/
def Reachable (R : Finset O) : Prop := ∃ l : List O, A.ValidSeq ∅ l ∧ l.toFinset = Rᶜ

/-- **An intrinsic set**: reachable, and one district of the graph it reaches. -/
def Intrinsic (D : Finset O) : Prop :=
  A.Reachable D ∧ D.Nonempty ∧ ∀ d ∈ D, (A.fixG Dᶜ).dis d = D

variable {A}

@[simp] theorem validSeq_nil (W : Finset O) : A.ValidSeq W [] := trivial

@[simp] theorem validSeq_cons {W : Finset O} {r : O} {l : List O} :
    A.ValidSeq W (r :: l) ↔ A.Fixable W r ∧ A.ValidSeq (insert r W) l := Iff.rfl

/-- A valid sequence fixes no vertex twice, and none that was fixed before. -/
theorem validSeq_nodup {W : Finset O} {l : List O} (h : A.ValidSeq W l) :
    l.Nodup ∧ ∀ r ∈ l, r ∉ W := by
  induction l generalizing W with
  | nil => simp
  | cons r l ih =>
    obtain ⟨hr, hl⟩ := h
    obtain ⟨hnd, hout⟩ := ih hl
    refine ⟨List.nodup_cons.mpr ⟨fun hm => hout r hm (Finset.mem_insert_self r W), hnd⟩, ?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hr.1
    · exact fun htW => hout t ht (Finset.mem_insert_of_mem htW)

/-- Appending: a valid sequence followed by one valid after it. -/
theorem validSeq_append {W : Finset O} {l l' : List O} :
    A.ValidSeq W (l ++ l') ↔ A.ValidSeq W l ∧ A.ValidSeq (W ∪ l.toFinset) l' := by
  induction l generalizing W with
  | nil => simp
  | cons r l ih =>
    simp only [List.cons_append, validSeq_cons, ih, List.toFinset_cons, and_assoc]
    rw [show insert r W ∪ l.toFinset = W ∪ insert r l.toFinset by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto]

end PearlDoCalculus.ADMG
