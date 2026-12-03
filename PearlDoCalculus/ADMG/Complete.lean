/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.ADMG.Embed
public import PearlDoCalculus.ADMG.MSep
public import PearlDoCalculus.Hedge.Complete
public import PearlDoCalculus.Idc.Complete

/-!
# The ID check on the exogenous form (A5), and completeness without root latents (A6, A7)

`docs/design-admg.md`, unit 5. The ID check gives the same answer on `G`, whose latents
may have parents, and on its exogenous form `exo G U` (A5, `idCheck_exo`). Since the
latents of `exo G U` are roots, the completeness theorem `Hedge.idCheck_iff` applies there,
and the embedding A4 carries its counterexample back to `G` (A6, `idCheck_iff_general`).

**IDENTIFY without fuel.** `IdAlgo.identifyN` shrinks a set `T ⊇ C` until the ancestors of
`C` inside it are `C` (yes) or all of `T` (no). Call `F` *good* for `C` (`Good`) when
`C ⊆ F`, every vertex of `F` is an ancestor of `C` inside `F`, and `F` is the c-closure of
`C` inside itself. Good sets are kept by every round, and the set where the run stops with
no is good, so `identifyTop G U D` says yes exactly when `D` is the only good set
(`identifyTop_iff`); the fuel `|V| + 1` always suffices (`identifyN_iff`).

**A5.** Two predicates on sets carry the comparison of `G` with `E = exo G U`:
`LatClosed` (every latent parent of a vertex of the set is in it) and `ObsBelow` (every
latent of the set reaches an observed vertex of the set through latents). An edge
`a → c` of `E` is a path of `G` from `a` to `c` through latents, and on sets with these
properties the ancestors and c-closures computed in `G` and in `E` agree
(`ancIn_exo_subset`, `ancIn_subset_exo`, `ccIn_exo_subset`, `ccIn_subset_exo`). So the
two checks compute the same ancestral set `S` and the same c-components `D` in the cut
graphs (`cutIn_exo`), and on each `D`:

* a good set of `G` is a good set of `E` (`good_exo_of_good`);
* a good set `F` of `E`, enlarged by the latents on the paths that realize its edges, is
  a good set of `G` (`good_of_good_exo`).

The computed sets themselves differ: `G` may close `D` over latents that `E` drops (a
latent with no observed descendant, or a latent child shared by two latents), and its run
may take one more round. Only the good sets are compared, so this does not matter.

**A6.** If the check says no on `G`, it says no on `E` (A5); `Hedge.idCheck_iff` gives value
types `α` for which the effect is not identifiable on `E`, and A4 gives the value types
`embedTypes G U α` on `G`.

**A7.** The IDC check moves the conditioning vertices that rule 2 allows, by
d-separation of observed sets in `G_{X̄ ∪ M, w̲}`; cutting edges commutes with the
exogenous form (`cutOut_exo`), so A3 gives the same moved set on `G` and on `exo G U`
(`movedSet_exo`), and A5 the same check (`idcCheck_exo`). The completeness of IDC on
`exo G U` (`Idc.idcCheck_iff`) and A4 for conditional effects
(`identifiableCond_exo_of_embed`) then give `idcCheck_iff_general`.

**Main results.** `Good`, `identifyN_iff`, `identifyTop_iff`, `LatClosed`, `ObsBelow`,
`cutIn_exo`, `identifyTop_exo`, `idCheck_exo` (A5), `idCheck_iff_general` (A6),
`cutOut_exo`, `movedSet_exo`, `idcCheck_exo`, `identifiableCond_exo_of_embed`,
`idcCheck_iff_general` (A7).
-/

@[expose] public section

open PearlDoCalculus DAG DoCalculus Identification IdAlgo

namespace PearlDoCalculus.ADMG

/-! ## Graphs with the same edges -/

section ext

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Two DAGs with the same edges and the same rank are equal. -/
theorem dag_ext {G G' : DAG V} (he : ∀ a b, G.edge a b ↔ G'.edge a b)
    (hr : ∀ a, G.rank a = G'.rank a) : G = G' := by
  obtain ⟨e, de, r, m⟩ := G
  obtain ⟨e', de', r', m'⟩ := G'
  have h1 : e = e' := funext fun a => funext fun b => propext (he a b)
  have h2 : r = r' := funext hr
  subst h1 h2
  have h3 : de = de' := Subsingleton.elim _ _
  subst h3
  rfl

variable {G : DAG V} {U X : Finset V}

/-- A path through latents in `G_{X̄}`, for observed `X`, is one in `G` that does not end
in `X`. -/
lemma latReach_cutIn (hX : X ⊆ Uᶜ) {a c : V} :
    c ∈ latReach (cutIn G X) U a ↔ c ∈ latReach G U a ∧ c ∉ X := by
  constructor
  · intro h
    obtain ⟨b, hab, hbc⟩ := mem_latReach.mp h
    refine ⟨mem_latReach.mpr ⟨b, hab.1, rtg_map id (fun _ _ h => ⟨h.1, h.2.1⟩) hbc⟩, ?_⟩
    rcases Relation.ReflTransGen.cases_tail hbc with rfl | ⟨d, _, hdc⟩
    · exact hab.2
    · exact hdc.2.2
  · rintro ⟨h, hcX⟩
    obtain ⟨b, hab, hbc⟩ := mem_latReach.mp h
    have key : ∀ c, Relation.ReflTransGen (latEdge G U) b c → c ∉ X →
        Relation.ReflTransGen (latEdge (cutIn G X) U) b c ∧ b ∉ X := by
      intro c hbc
      induction hbc with
      | refl => exact fun h => ⟨.refl, h⟩
      | @tail c' c _ hst ih =>
        intro hc
        have hc' : c' ∉ X := fun h => Finset.mem_compl.mp (hX h) hst.1
        obtain ⟨h1, h2⟩ := ih hc'
        exact ⟨h1.tail ⟨hst.1, hst.2, hc⟩, h2⟩
    obtain ⟨h1, h2⟩ := key c hbc hcX
    exact mem_latReach.mpr ⟨b, ⟨hab, h2⟩, h1⟩

/-- **Cutting the edges into an observed `X` commutes with the exogenous form.** -/
theorem cutIn_exo (hX : X ⊆ Uᶜ) : cutIn (exo G U) X = exo (cutIn G X) U := by
  refine dag_ext (fun a c => ?_) (fun _ => rfl)
  show ((c ∉ U ∧ c ∈ latReach G U a) ∧ c ∉ X) ↔ (c ∉ U ∧ c ∈ latReach (cutIn G X) U a)
  rw [latReach_cutIn hX]
  tauto

/-- A path through latents of `G_{X̄}` is one of `G`. -/
lemma latReach_cutIn_subset {a c : V} (h : c ∈ latReach (cutIn G X) U a) :
    c ∈ latReach G U a := by
  obtain ⟨b, hab, hbc⟩ := mem_latReach.mp h
  exact mem_latReach.mpr ⟨b, hab.1, rtg_map id (fun _ _ h => ⟨h.1, h.2.1⟩) hbc⟩

end ext

/-! ## IDENTIFY without fuel -/

section identify

variable {V : Type*} [DecidableEq V] [Fintype V] (K : DAG V) (U : Finset V)

/-- `ancIn K T C` lies in every set that contains `C` and the parents inside `T` of its
vertices. -/
lemma ancIn_subset_of {T C B : Finset V} (hC : C ⊆ B)
    (h : ∀ v ∈ T, ∀ a ∈ B, K.edge v a → v ∈ B) : ancIn K T C ⊆ B :=
  Finset.iterate_subset B (ancStep K T) (fun X hX v hv => by
    rcases Finset.mem_union.mp hv with h1 | h1
    · exact hX h1
    · obtain ⟨hvT, a, ha, e⟩ := Finset.mem_filter.mp h1
      exact h v hvT a (hX ha) e) C hC _

/-- `ccIn K U T C` lies in every set that contains `C` and is closed under latent steps
inside `T`. -/
lemma ccIn_subset_of {T C B : Finset V} (hC : C ⊆ B)
    (h : ∀ w ∈ T, ∀ b ∈ B, ((b ∈ U ∧ K.edge b w) ∨ (w ∈ U ∧ K.edge w b)) → w ∈ B) :
    ccIn K U T C ⊆ B :=
  Finset.iterate_subset B (ccStep K U T) (fun X hX w hw => by
    rcases Finset.mem_union.mp hw with h1 | h1
    · exact hX h1
    · obtain ⟨hwT, b, hb, hr⟩ := Finset.mem_filter.mp h1
      exact h w hwT b (hX hb) hr) C hC _

lemma ancIn_mono {T T' C : Finset V} (hC : C ⊆ T) (hT : T ⊆ T') :
    ancIn K T C ⊆ ancIn K T' C :=
  ancIn_subset_of K (anc_sup K T' C) fun v hv a ha e =>
    anc_closed K T' C (hC.trans hT) v (hT hv) ⟨a, ha, e⟩

lemma ccIn_mono {T T' C : Finset V} (hC : C ⊆ T) (hT : T ⊆ T') :
    ccIn K U T C ⊆ ccIn K U T' C :=
  ccIn_subset_of K U (cc_sup K U T' C) fun w hw b hb hr =>
    cc_closed K U T' C (hC.trans hT) w (hT hw) ⟨b, hb, hr⟩

lemma ccIn_idem {A C : Finset V} (hC : C ⊆ A) :
    ccIn K U (ccIn K U A C) C = ccIn K U A C := by
  refine Finset.Subset.antisymm (ccIn_subset K U _ C (cc_sup K U A C)) ?_
  refine ccIn_subset_of K U (cc_sup K U _ C) fun w hw b hb hr => ?_
  have hbK : b ∈ ccIn K U A C := ccIn_subset K U _ C (cc_sup K U A C) hb
  exact cc_closed K U _ C (cc_sup K U A C) w
    (cc_closed K U A C hC w hw ⟨b, hbK, hr⟩) ⟨b, hb, hr⟩

/-- **A good set for `C`**: it contains `C`, every vertex is an ancestor of `C` inside it,
and it is the c-closure of `C` inside itself. -/
def Good (C F : Finset V) : Prop :=
  C ⊆ F ∧ ancIn K F C = F ∧ ccIn K U F C = F

/-- A good set inside `T` lies inside the ancestors of `C` in `T` and inside the
c-closure of `C` in any `A` that contains it. -/
lemma good_subset_ancIn {C F T : Finset V} (hF : Good K U C F) (hFT : F ⊆ T) :
    F ⊆ ancIn K T C := by
  have := ancIn_mono K hF.1 hFT
  rwa [hF.2.1] at this

lemma good_subset_ccIn {C F A : Finset V} (hF : Good K U C F) (hFA : F ⊆ A) :
    F ⊆ ccIn K U A C := by
  have := ccIn_mono K U hF.1 hFA
  rwa [hF.2.2] at this

/-- **IDENTIFY without fuel**: from a c-closed `T ⊇ C`, with enough fuel, the run says
yes exactly when `C` is the only good set inside `T`. -/
theorem identifyN_iff (n : ℕ) (T C : Finset V) (hC : C ⊆ T) (hT : ccIn K U T C = T)
    (hn : T.card < n + C.card) :
    identifyN K U n T C = true ↔ ∀ F, Good K U C F → F ⊆ T → F = C := by
  induction n generalizing T with
  | zero =>
    have := Finset.card_le_card hC
    omega
  | succ n ih =>
    simp only [identifyN]
    split_ifs with h1 h2
    · simp only [true_iff]
      intro F hF hFT
      exact Finset.Subset.antisymm (h1 ▸ good_subset_ancIn K U hF hFT) hF.1
    · simp only [false_iff, not_forall]
      exact ⟨T, ⟨hC, h2, hT⟩, subset_rfl, fun e => h1 (h2.trans e)⟩
    · have hA : ancIn K T C ⊆ T := ancIn_subset K T C hC
      have hCA : C ⊆ ancIn K T C := anc_sup K T C
      have hT'A : ccIn K U (ancIn K T C) C ⊆ ancIn K T C := ccIn_subset K U _ C hCA
      have hlt : (ancIn K T C).card < T.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hA, h2⟩)
      have hle := Finset.card_le_card hT'A
      rw [ih _ (cc_sup K U _ C) (ccIn_idem K U hCA) (by omega)]
      exact ⟨fun h F hF hFT => h F hF (good_subset_ccIn K U hF (good_subset_ancIn K U hF hFT)),
        fun h F hF hFT => h F hF (hFT.trans (hT'A.trans hA))⟩

/-- **`identifyTop` without fuel**: it says yes exactly when `D` is the only good set. -/
theorem identifyTop_iff (D : Finset V) :
    identifyTop K U D = true ↔ ∀ F, Good K U D F → F = D := by
  unfold identifyTop
  have hD : D ⊆ ccIn K U Finset.univ D := cc_sup K U _ D
  rw [identifyN_iff K U _ _ D hD (ccIn_idem K U (Finset.subset_univ D))
    (by have := Finset.card_le_univ (ccIn K U Finset.univ D); omega)]
  exact ⟨fun h F hF => h F hF (good_subset_ccIn K U hF (Finset.subset_univ F)),
    fun h F hF _ => h F hF⟩

end identify

/-! ## Ancestors and c-closures in `G` and in `exo G U` -/

section compare

variable {V : Type*} [DecidableEq V] [Fintype V] (G : DAG V) (U : Finset V)

/-- Every latent parent of a vertex of `B` is in `B`. -/
def LatClosed (B : Finset V) : Prop := ∀ a b, latEdge G U a b → b ∈ B → a ∈ B

/-- Every latent of `B` reaches an observed vertex of `B` through latents. -/
def ObsBelow (B : Finset V) : Prop :=
  ∀ u ∈ B, u ∈ U → ∃ o ∈ B, o ∉ U ∧ o ∈ latReach G U u

variable {G U}

lemma mem_of_chain_back {B : Finset V} (hB : LatClosed G U B) {c b : V}
    (h : Relation.ReflTransGen (latEdge G U) c b) (hb : b ∈ B) : c ∈ B := by
  induction h with
  | refl => exact hb
  | tail _ hst ih => exact ih (hB _ _ hst hb)

lemma latClosed_univ : LatClosed G U Finset.univ := fun _ _ _ _ => Finset.mem_univ _

lemma latClosed_ancIn {T C : Finset V} (hT : LatClosed G U T) (hC : C ⊆ T) :
    LatClosed G U (ancIn G T C) := fun a b hab hb =>
  anc_closed G T C hC a (hT a b hab (ancIn_subset G T C hC hb)) ⟨b, hb, hab.2⟩

lemma latClosed_ccIn {A C : Finset V} (hA : LatClosed G U A) (hC : C ⊆ A) :
    LatClosed G U (ccIn G U A C) := fun a b hab hb =>
  cc_closed G U A C hC a (hA a b hab (ccIn_subset G U A C hC hb)) ⟨b, hb, Or.inr hab⟩

/-- Along a path through latents, the c-closure in a latent-closed set goes forward. -/
lemma mem_ccIn_of_chain {A C : Finset V} (hA : LatClosed G U A) (hC : C ⊆ A) {c o : V}
    (h : Relation.ReflTransGen (latEdge G U) c o) (ho : o ∈ A) (hc : c ∈ ccIn G U A C) :
    o ∈ ccIn G U A C := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hc
  | @head c c' hcc' hc'o ih =>
    exact ih (cc_closed G U A C hC c' (mem_of_chain_back hA hc'o ho) ⟨c, hc, Or.inl hcc'⟩)

lemma obsBelow_of_noLatent {C : Finset V} (h : ∀ v ∈ C, v ∉ U) : ObsBelow G U C :=
  fun u hu huU => absurd huU (h u hu)

/-- The ancestors in `exo G U` lie among those in `G`, inside a latent-closed set. -/
theorem ancIn_exo_subset {T C : Finset V} (hT : LatClosed G U T) (hC : C ⊆ T) :
    ancIn (exo G U) T C ⊆ ancIn G T C := by
  refine ancIn_subset_of _ (anc_sup G T C) fun v hv a ha e => ?_
  obtain ⟨c, hvc, hca⟩ := mem_latReach.mp e.2
  exact anc_closed G T C hC v hv ⟨c, mem_of_chain_back (latClosed_ancIn hT hC) hca ha, hvc⟩

open Classical in
/-- The ancestors of `C` in `exo G U` keep `ObsBelow`. -/
lemma obsBelow_ancIn_exo {T C : Finset V} (hQ : ObsBelow G U C) (hC : C ⊆ T) :
    ObsBelow G U (ancIn (exo G U) T C) := by
  set B := ancIn (exo G U) T C
  have key : B ⊆ B.filter (fun u => u ∈ U → ∃ o ∈ B, o ∉ U ∧ o ∈ latReach G U u) := by
    refine ancIn_subset_of _ (fun c hc => Finset.mem_filter.mpr ⟨anc_sup _ T C hc, ?_⟩)
      fun v hv a ha e => Finset.mem_filter.mpr ⟨anc_closed _ T C hC v hv
        ⟨a, (Finset.mem_filter.mp ha).1, e⟩, fun _ => ⟨a, (Finset.mem_filter.mp ha).1, e⟩⟩
    intro hcU
    obtain ⟨o, ho, hoU, hl⟩ := hQ c hc hcU
    exact ⟨o, anc_sup _ T C ho, hoU, hl⟩
  exact fun u hu => (Finset.mem_filter.mp (key hu)).2

open Classical in
/-- The ancestors of `C` in `G` keep `ObsBelow`. -/
lemma obsBelow_ancIn {T C : Finset V} (hQ : ObsBelow G U C) (hC : C ⊆ T) :
    ObsBelow G U (ancIn G T C) := by
  set B := ancIn G T C
  have key : B ⊆ B.filter (fun u => u ∈ U → ∃ o ∈ B, o ∉ U ∧ o ∈ latReach G U u) := by
    refine ancIn_subset_of _ (fun c hc => Finset.mem_filter.mpr ⟨anc_sup _ T C hc, ?_⟩)
      fun v hv a ha e => Finset.mem_filter.mpr ⟨anc_closed _ T C hC v hv
        ⟨a, (Finset.mem_filter.mp ha).1, e⟩, fun _ => ?_⟩
    · intro hcU
      obtain ⟨o, ho, hoU, hl⟩ := hQ c hc hcU
      exact ⟨o, anc_sup _ T C ho, hoU, hl⟩
    · by_cases haU : a ∈ U
      · obtain ⟨o, ho, hoU, hl⟩ := (Finset.mem_filter.mp ha).2 haU
        exact ⟨o, ho, hoU, latReach_trans (latReach_of_edge e) haU hl⟩
      · exact ⟨a, (Finset.mem_filter.mp ha).1, haU, latReach_of_edge e⟩
  exact fun u hu => (Finset.mem_filter.mp (key hu)).2

/-- The ancestors in `G` lie among those in `exo G U`, when the latents of `C` reach
observed vertices of `C`. -/
theorem ancIn_subset_exo {T C : Finset V} (hQ : ObsBelow G U C) (hC : C ⊆ T) :
    ancIn G T C ⊆ ancIn (exo G U) T C := by
  refine ancIn_subset_of _ (anc_sup _ T C) fun v hv a ha e => ?_
  by_cases haU : a ∈ U
  · obtain ⟨o, ho, hoU, hl⟩ := obsBelow_ancIn_exo hQ hC a ha haU
    exact anc_closed _ T C hC v hv
      ⟨o, ho, hoU, latReach_trans (latReach_of_edge e) haU hl⟩
  · exact anc_closed _ T C hC v hv ⟨a, ha, haU, latReach_of_edge e⟩

/-- The c-closure in `exo G U` lies in the one in `G`, inside a latent-closed set. -/
theorem ccIn_exo_subset {A C : Finset V} (hA : LatClosed G U A) (hC : C ⊆ A) :
    ccIn (exo G U) U A C ⊆ ccIn G U A C := by
  refine ccIn_subset_of _ U (cc_sup G U A C) fun w hw b hb hr => ?_
  rcases hr with ⟨hbU, -, hl⟩ | ⟨hwU, -, hl⟩
  · obtain ⟨c, hbc, hcw⟩ := mem_latReach.mp hl
    have hc : c ∈ ccIn G U A C :=
      cc_closed G U A C hC c (mem_of_chain_back hA hcw hw) ⟨b, hb, Or.inl ⟨hbU, hbc⟩⟩
    exact mem_ccIn_of_chain hA hC hcw hw hc
  · obtain ⟨c, hwc, hcb⟩ := mem_latReach.mp hl
    exact cc_closed G U A C hC w hw
      ⟨c, mem_of_chain_back (latClosed_ccIn hA hC) hcb hb, Or.inr ⟨hwU, hwc⟩⟩

open Classical in
/-- Every latent of the c-closure in `exo G U` has an observed child in `exo G U` inside
it. -/
lemma obsBelow_ccIn_exo {A C : Finset V} (hQ : ObsBelow G U C) (hC : C ⊆ A) :
    ObsBelow G U (ccIn (exo G U) U A C) := by
  set K := ccIn (exo G U) U A C
  have key : K ⊆ K.filter (fun u => u ∈ U → ∃ o ∈ K, o ∉ U ∧ o ∈ latReach G U u) := by
    refine ccIn_subset_of _ U (fun c hc => Finset.mem_filter.mpr ⟨cc_sup _ U A C hc, ?_⟩)
      fun w hw b hb hr => Finset.mem_filter.mpr ⟨cc_closed _ U A C hC w hw
        ⟨b, (Finset.mem_filter.mp hb).1, hr⟩, fun hwU => ?_⟩
    · intro hcU
      obtain ⟨o, ho, hoU, hl⟩ := hQ c hc hcU
      exact ⟨o, cc_sup _ U A C ho, hoU, hl⟩
    · rcases hr with ⟨-, hwU', -⟩ | ⟨-, hbU, hl⟩
      · exact absurd hwU hwU'
      · exact ⟨b, (Finset.mem_filter.mp hb).1, hbU, hl⟩
  exact fun u hu => (Finset.mem_filter.mp (key hu)).2

/-- The c-closure in `G` lies in the one in `exo G U`, when the latents of `A` and of `C`
reach observed vertices inside them. -/
theorem ccIn_subset_exo {A C : Finset V} (hQC : ObsBelow G U C) (hQA : ObsBelow G U A)
    (hC : C ⊆ A) : ccIn G U A C ⊆ ccIn (exo G U) U A C := by
  set K := ccIn (exo G U) U A C
  refine ccIn_subset_of _ U (cc_sup _ U A C) fun w hw b hb hr => ?_
  rcases hr with ⟨hbU, e⟩ | ⟨hwU, e⟩
  · by_cases hwU : w ∈ U
    · obtain ⟨o, ho, hoU, hl⟩ := hQA w hw hwU
      have hoK : o ∈ K := cc_closed _ U A C hC o ho
        ⟨b, hb, Or.inl ⟨hbU, hoU, latReach_trans (latReach_of_edge e) hwU hl⟩⟩
      exact cc_closed _ U A C hC w hw ⟨o, hoK, Or.inr ⟨hwU, hoU, hl⟩⟩
    · exact cc_closed _ U A C hC w hw ⟨b, hb, Or.inl ⟨hbU, hwU, latReach_of_edge e⟩⟩
  · by_cases hbU : b ∈ U
    · obtain ⟨o, ho, hoU, hl⟩ := obsBelow_ccIn_exo hQC hC b hb hbU
      exact cc_closed _ U A C hC w hw
        ⟨o, ho, Or.inr ⟨hwU, hoU, latReach_trans (latReach_of_edge e) hbU hl⟩⟩
    · exact cc_closed _ U A C hC w hw ⟨b, hb, Or.inr ⟨hwU, hbU, latReach_of_edge e⟩⟩

/-- The c-closure of `C` in a latent-closed set with `ObsBelow` keeps `ObsBelow`. -/
lemma obsBelow_ccIn {A C : Finset V} (hA : LatClosed G U A) (hQA : ObsBelow G U A)
    (hC : C ⊆ A) : ObsBelow G U (ccIn G U A C) := by
  intro u hu huU
  have huA := ccIn_subset G U A C hC hu
  obtain ⟨o, ho, hoU, hl⟩ := hQA u huA huU
  obtain ⟨c, huc, hco⟩ := mem_latReach.mp hl
  have hc : c ∈ ccIn G U A C :=
    cc_closed G U A C hC c (mem_of_chain_back hA hco ho) ⟨u, hu, Or.inl ⟨huU, huc⟩⟩
  exact ⟨o, mem_ccIn_of_chain hA hC hco ho hc, hoU, hl⟩

end compare

/-! ## Good sets in `G` and in `exo G U` -/

section good

variable {V : Type*} [DecidableEq V] [Fintype V] {G : DAG V} {U D : Finset V}

/-- **A good set of `G` is a good set of `exo G U`.** -/
theorem good_exo_of_good (hQ : ObsBelow G U D) {F : Finset V} (hF : Good G U D F) :
    Good (exo G U) U D F := by
  obtain ⟨hDF, hanc, hcc⟩ := hF
  have hQF : ObsBelow G U F := hanc ▸ obsBelow_ancIn hQ hDF
  refine ⟨hDF, Finset.Subset.antisymm (ancIn_subset _ F D hDF) ?_,
    Finset.Subset.antisymm (ccIn_subset _ U F D hDF) ?_⟩
  · calc F = ancIn G F D := hanc.symm
      _ ⊆ ancIn (exo G U) F D := ancIn_subset_exo hQ hDF
  · calc F = ccIn G U F D := hcc.symm
      _ ⊆ ccIn (exo G U) U F D := ccIn_subset_exo hQ hQF hDF

open Classical in
/-- **A good set of `exo G U`, with the latents on the paths that realize its edges, is a
good set of `G`.** -/
theorem good_of_good_exo {F : Finset V} (hF : Good (exo G U) U D F) :
    ∃ F', F ⊆ F' ∧ Good G U D F' := by
  obtain ⟨hDF, hanc, hcc⟩ := hF
  let Anch : V → Prop := fun c => ∃ a ∈ F, c ∈ latReach G U a
  let M : Finset V := Finset.univ.filter fun u =>
    u ∈ U ∧ Anch u ∧ ∃ o ∈ F, o ∉ U ∧ o ∈ latReach G U u
  let F' := F ∪ M
  have hDF' : D ⊆ F' := hDF.trans Finset.subset_union_left
  have memF : ∀ v ∈ F', v ∉ U → v ∈ F := fun v hv hvU => by
    rcases Finset.mem_union.mp hv with h | h
    · exact h
    · exact absurd (Finset.mem_filter.mp h).2.1 hvU
  -- the vertices on a path through latents from an anchored vertex to `F` lie in `F'`
  have m1 : ∀ c o, Relation.ReflTransGen (latEdge G U) c o → o ∈ F → o ∉ U → Anch c →
      c ∈ F' := by
    intro c o h ho hoU hc
    rcases Relation.ReflTransGen.cases_head h with rfl | ⟨c', hcc', hc'o⟩
    · exact Finset.mem_union_left _ ho
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcc'.1, hc,
        o, ho, hoU, mem_latReach.mpr ⟨c', hcc'.2, hc'o⟩⟩)
  have m2 : ∀ c d, Anch c → c ∈ U → G.edge c d → Anch d := fun c d ⟨a, ha, hl⟩ hcU e =>
    ⟨a, ha, latReach_tail hl hcU e⟩
  have m3 : ∀ b c, b ∈ F' → b ∈ U → G.edge b c → Anch c := fun b c hb hbU e => by
    rcases Finset.mem_union.mp hb with h | h
    · exact ⟨b, h, latReach_of_edge e⟩
    · exact m2 b c (Finset.mem_filter.mp h).2.2.1 hbU e
  -- back along a path, into a set closed under latent parents in `F'`
  have back : ∀ (B : Finset V), (∀ a b, a ∈ F' → latEdge G U a b → b ∈ B → a ∈ B) →
      ∀ c o, Relation.ReflTransGen (latEdge G U) c o → o ∈ F → o ∉ U → o ∈ B → Anch c →
        c ∈ B := by
    intro B hB c o h ho hoU hoB
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ => hoB
    | @head c c' hcc' hc'o ih =>
      intro hc
      exact hB c c' (m1 c o (.head hcc' hc'o) ho hoU hc) hcc'
        (ih (m2 c c' hc hcc'.1 hcc'.2))
  set B := ancIn G F' D
  set K := ccIn G U F' D
  have hBcl : ∀ a b, a ∈ F' → latEdge G U a b → b ∈ B → a ∈ B := fun a b ha hab hb =>
    anc_closed G F' D hDF' a ha ⟨b, hb, hab.2⟩
  have hKcl : ∀ a b, a ∈ F' → latEdge G U a b → b ∈ K → a ∈ K := fun a b ha hab hb =>
    cc_closed G U F' D hDF' a ha ⟨b, hb, Or.inr hab⟩
  -- forward along a path, in `K`
  have fwd : ∀ c o, Relation.ReflTransGen (latEdge G U) c o → o ∈ F → o ∉ U → Anch c →
      c ∈ K → o ∈ K := by
    intro c o h ho hoU
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ h => h
    | @head c c' hcc' hc'o ih =>
      intro hc hcK
      have hc' := m2 c c' hc hcc'.1 hcc'.2
      exact ih hc' (cc_closed G U F' D hDF' c' (m1 c' o hc'o ho hoU hc')
        ⟨c, hcK, Or.inl hcc'⟩)
  -- `F'` is ancestral for `D`
  have hFB : F ⊆ B := by
    rw [← hanc]
    refine ancIn_subset_of _ (anc_sup G F' D) fun v hv a ha e => ?_
    obtain ⟨haU, hl⟩ := e
    obtain ⟨c, hvc, hca⟩ := mem_latReach.mp hl
    have haF := memF a (ancIn_subset G F' D hDF' ha) haU
    exact anc_closed G F' D hDF' v (Finset.mem_union_left _ hv)
      ⟨c, back B hBcl c a hca haF haU ha ⟨v, hv, latReach_of_edge hvc⟩, hvc⟩
  have hMB : M ⊆ B := by
    intro u hu
    obtain ⟨-, huU, hanch, o, ho, hoU, hl⟩ := Finset.mem_filter.mp hu
    obtain ⟨c, huc, hco⟩ := mem_latReach.mp hl
    exact anc_closed G F' D hDF' u (Finset.mem_union_right _ hu)
      ⟨c, back B hBcl c o hco ho hoU (hFB ho) (m2 u c hanch huU huc), huc⟩
  -- `F'` is c-closed for `D`
  have hFK : F ⊆ K := by
    rw [← hcc]
    refine ccIn_subset_of _ U (cc_sup G U F' D) fun w hw b hb hr => ?_
    have hbF' : b ∈ F' := ccIn_subset G U F' D hDF' hb
    rcases hr with ⟨hbU, hwU, hl⟩ | ⟨hwU, hbU, hl⟩
    · obtain ⟨c, hbc, hcw⟩ := mem_latReach.mp hl
      have hc := m3 b c hbF' hbU hbc
      exact fwd c w hcw hw hwU hc (cc_closed G U F' D hDF' c (m1 c w hcw hw hwU hc)
        ⟨b, hb, Or.inl ⟨hbU, hbc⟩⟩)
    · obtain ⟨c, hwc, hcb⟩ := mem_latReach.mp hl
      have hbF := memF b hbF' hbU
      exact cc_closed G U F' D hDF' w (Finset.mem_union_left _ hw)
        ⟨c, back K hKcl c b hcb hbF hbU hb ⟨w, hw, latReach_of_edge hwc⟩, Or.inr ⟨hwU, hwc⟩⟩
  have hMK : M ⊆ K := by
    intro u hu
    obtain ⟨-, huU, hanch, o, ho, hoU, hl⟩ := Finset.mem_filter.mp hu
    obtain ⟨c, huc, hco⟩ := mem_latReach.mp hl
    exact cc_closed G U F' D hDF' u (Finset.mem_union_right _ hu)
      ⟨c, back K hKcl c o hco ho hoU (hFK ho) (m2 u c hanch huU huc), Or.inr ⟨huU, huc⟩⟩
  refine ⟨F', Finset.subset_union_left, hDF',
    Finset.Subset.antisymm (ancIn_subset G F' D hDF') (Finset.union_subset hFB hMB),
    Finset.Subset.antisymm (ccIn_subset G U F' D hDF') (Finset.union_subset hFK hMK)⟩

/-- **`identifyTop` is the same on `G` and on `exo G U`**, for a `D` whose latents reach
observed vertices of `D`. -/
theorem identifyTop_exo (hQ : ObsBelow G U D) :
    identifyTop (exo G U) U D = identifyTop G U D := by
  rw [Bool.eq_iff_iff, identifyTop_iff, identifyTop_iff]
  constructor
  · intro h F hF
    exact h F (good_exo_of_good hQ hF)
  · intro h F hF
    obtain ⟨F', hFF', hF'⟩ := good_of_good_exo hF
    exact Finset.Subset.antisymm (h F' hF' ▸ hFF') hF.1

end good

/-! ## A5 and A6 -/

section main

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- **A5: the ID check gives the same answer on `G` and on its exogenous form**, for
observed `X` and `Y`. -/
theorem idCheck_exo (G : DAG V) (U X Y : Finset V) (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ) :
    idCheck (exo G U) U X Y = idCheck G U X Y := by
  unfold idCheck
  rw [cutIn_exo hXO]
  set H := cutIn G X
  have hYO : ∀ v ∈ Y, v ∉ U := fun v hv => Finset.mem_compl.mp (hY hv)
  have hS : ancIn (exo H U) Finset.univ Y = ancIn H Finset.univ Y :=
    Finset.Subset.antisymm (ancIn_exo_subset latClosed_univ (Finset.subset_univ Y))
      (ancIn_subset_exo (obsBelow_of_noLatent hYO) (Finset.subset_univ Y))
  rw [hS]
  set S := ancIn H Finset.univ Y
  have hSl : LatClosed H U S := latClosed_ancIn latClosed_univ (Finset.subset_univ Y)
  have hSq : ObsBelow H U S := obsBelow_ancIn (obsBelow_of_noLatent hYO) (Finset.subset_univ Y)
  have key : ∀ y ∈ S, y ∉ U →
      identifyTop (exo G U) U (ccIn (exo H U) U S {y}) =
        identifyTop G U (ccIn H U S {y}) := by
    intro y hy hyU
    have hyS : ({y} : Finset V) ⊆ S := Finset.singleton_subset_iff.mpr hy
    have hQy : ObsBelow H U {y} :=
      obsBelow_of_noLatent fun v hv => (Finset.mem_singleton.mp hv) ▸ hyU
    rw [Finset.Subset.antisymm (ccIn_exo_subset hSl hyS) (ccIn_subset_exo hQy hSq hyS)]
    refine identifyTop_exo fun u hu huU => ?_
    obtain ⟨o, ho, hoU, hl⟩ := obsBelow_ccIn hSl hSq hyS u hu huU
    exact ⟨o, ho, hoU, latReach_cutIn_subset hl⟩
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  exact forall₂_congr fun y hy => imp_congr_right fun hyU => imp_congr_right fun _ => by
    rw [key y hy hyU]

end main

section A6

variable {V : Type} [DecidableEq V] [Fintype V]

/-- **A6: the completeness of the ID check without the hypothesis that the latents are
roots.** For observed `X` and `Y`, disjoint, the check says yes exactly when `P(Y | do(X))`
is identifiable for all value types.

The vertex type lies in `Type`, so that the value types `ADMG.embedTypes G U α` of the
counterexample, built by A4 from those of `Hedge.idCheck_iff` on `exo G U`, lie in `Type`
like the value types the statement quantifies over. -/
theorem idCheck_iff_general (G : DAG V) (U X Y : Finset V) (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ)
    (hXY : ∀ y ∈ Y, y ∉ X) :
    idCheck G U X Y = true ↔
      ∀ (α : V → Type) [∀ v, Nonempty (α v)], Identifiable G α Uᶜ X Y := by
  constructor
  · intro h α _
    exact idCheck_sound G U X Y hXO hY h
  · intro h
    by_contra hc
    have hE : ¬ idCheck (exo G U) U X Y = true := by
      rw [idCheck_exo G U X Y hXO hY]
      exact hc
    rw [Hedge.idCheck_iff (exo G U) U X Y (exo_root G U) hXO hY hXY] at hE
    simp only [not_forall] at hE
    obtain ⟨α, hα, hni⟩ := hE
    have hinst : ∀ v, Nonempty (embedTypes G U α v) :=
      fun _ => ⟨fun w => Classical.choice (hα w.1)⟩
    exact not_identifiable_of_exo hXO hY hni (@h (embedTypes G U α) hinst)

end A6

/-! ## A7: conditional effects -/

section A7

section moved

variable {V : Type*} [DecidableEq V] [Fintype V] {G : DAG V} {U : Finset V}

/-- A path through latents in `G_{w̲}`, for an observed `w`, is one in `G` that does not
start at `w`. -/
lemma latReach_cutOut {w : V} (hw : w ∉ U) {a c : V} :
    c ∈ latReach (cutOut G {w}) U a ↔ a ≠ w ∧ c ∈ latReach G U a := by
  constructor
  · intro h
    obtain ⟨b, hab, hbc⟩ := mem_latReach.mp h
    exact ⟨fun e => hab.2 (Finset.mem_singleton.mpr e),
      mem_latReach.mpr ⟨b, hab.1, rtg_map id (fun _ _ h => ⟨h.1, h.2.1⟩) hbc⟩⟩
  · rintro ⟨haw, h⟩
    obtain ⟨b, hab, hbc⟩ := mem_latReach.mp h
    refine mem_latReach.mpr ⟨b, ⟨hab, fun e => haw (Finset.mem_singleton.mp e)⟩,
      rtg_map id (fun u v h => ⟨h.1, h.2, fun e => ?_⟩) hbc⟩
    exact hw ((Finset.mem_singleton.mp e) ▸ h.1)

/-- **Cutting the edges out of an observed `w` commutes with the exogenous form.** -/
theorem cutOut_exo {w : V} (hw : w ∉ U) : cutOut (exo G U) {w} = exo (cutOut G {w}) U := by
  refine dag_ext (fun a c => ?_) (fun _ => rfl)
  show ((c ∉ U ∧ c ∈ latReach G U a) ∧ a ∉ ({w} : Finset V)) ↔
    (c ∉ U ∧ c ∈ latReach (cutOut G {w}) U a)
  rw [latReach_cutOut hw, Finset.mem_singleton]
  tauto

open Classical in
/-- **The moved set of IDC is the same on `G` and on `exo G U`**, for observed sets. -/
theorem movedSet_exo {X Y W : Finset V} (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ) (hWO : W ⊆ Uᶜ) :
    Idc.movedSet (exo G U) X Y W = Idc.movedSet G X Y W := by
  have hmov : ∀ M ⊆ W, ∀ w ∈ W \ M, Idc.Movable (exo G U) X Y M (W \ M) w ↔
      Idc.Movable G X Y M (W \ M) w := by
    intro M hM w hw
    have hwU : w ∉ U := Finset.mem_compl.mp (hWO (Finset.sdiff_subset hw))
    have hXM : X ∪ M ⊆ Uᶜ := Finset.union_subset hXO (hM.trans hWO)
    unfold Idc.Movable
    rw [cutIn_exo hXM, cutOut_exo hwU]
    refine and_congr Iff.rfl (dsepSet_obs_exo ?_ hY ?_)
    · exact Finset.union_subset hXM (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans hWO))
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hwU)
  have hround : ∀ M ⊆ W, Idc.moveRound (exo G U) X Y W M = Idc.moveRound G X Y W M := by
    intro M hM
    unfold Idc.moveRound
    rw [Finset.filter_congr (fun w hw => hmov M hM w hw)]
  have key : ∀ k, (Idc.moveRound (exo G U) X Y W)^[k] ∅ = (Idc.moveRound G X Y W)^[k] ∅ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact hround _ (Finset.iterate_subset W (Idc.moveRound G X Y W)
        (Idc.moveRound_subset G X Y W) ∅ (Finset.empty_subset W) k)
  exact key W.card

/-- **The IDC check gives the same answer on `G` and on `exo G U`**, for observed sets. -/
theorem idcCheck_exo {X Y W : Finset V} (hXO : X ⊆ Uᶜ) (hY : Y ⊆ Uᶜ) (hWO : W ⊆ Uᶜ) :
    Idc.idcCheck (exo G U) U X Y W = Idc.idcCheck G U X Y W := by
  unfold Idc.idcCheck
  rw [movedSet_exo hXO hY hWO]
  have hM := Idc.movedSet_subset G X Y W
  exact idCheck_exo G U _ _ (Finset.union_subset hXO (hM.trans hWO))
    (Finset.union_subset hY (Finset.sdiff_subset.trans hWO))

end moved

variable {V : Type} [DecidableEq V] [Fintype V] {G : DAG V} {U : Finset V}

/-- **A4 for conditional effects**: if `P(Y | do(X), Z, W)` is identifiable on `G` with the
value types `embedTypes G U α`, it is identifiable on `exo G U` with `α`, for observed
sets. -/
theorem identifiableCond_exo_of_embed {α : V → Type} {X Y Z W : Finset V} (hX : X ⊆ Uᶜ)
    (hY : Y ⊆ Uᶜ) (hZ : Z ⊆ Uᶜ) (hW : W ⊆ Uᶜ)
    (h : Idc.IdentifiableCond G (embedTypes G U α) Uᶜ X Y Z W) :
    Idc.IdentifiableCond (exo G U) α Uᶜ X Y Z W := by
  intro M₁ M₂ hM hpos x t
  have hO : (Uᶜ : Finset V) ⊆ Uᶜ := subset_rfl
  have hS : Y ∪ Z ∪ (X ∪ W) ⊆ Uᶜ :=
    Finset.union_subset (Finset.union_subset hY hZ) (Finset.union_subset hX hW)
  have hS' : Z ∪ (X ∪ W) ⊆ Uᶜ := Finset.union_subset hZ (Finset.union_subset hX hW)
  have hM' : (embed G U M₁).marginal Uᶜ = (embed G U M₂).marginal Uᶜ := by
    rw [marginal_embed M₁ hO, marginal_embed M₂ hO, hM]
  have hpos' : ∀ a, (embed G U M₁).marginal Uᶜ a ≠ 0 := by
    intro a
    obtain ⟨b, rfl⟩ := exists_wrapS hO a
    rw [marginal_embed M₁ hO, map_wrapS_apply]
    exact hpos b
  have key := h (embed G U M₁) (embed G U M₂) hM' hpos' (wrapS G U hX x) (wrapS G U hS t)
  rw [restrict_wrapS hS hS', marginal_do_embed M₁ hX hS, marginal_do_embed M₂ hX hS,
    marginal_do_embed M₁ hX hS', marginal_do_embed M₂ hX hS', map_wrapS_apply,
    map_wrapS_apply, map_wrapS_apply, map_wrapS_apply] at key
  exact key

/-- **A7: the completeness of the IDC check without the hypothesis that the latents are
roots.** For observed, pairwise disjoint `X`, `Y`, `W`, the check says yes exactly when
`P(Y | do(X), W)` is identifiable for all value types.

As in A6, the vertex type lies in `Type`, so that the value types
`ADMG.embedTypes G U α` of the counterexample, built by A4 from those of
`Idc.idcCheck_iff` on `exo G U`, lie in `Type` like the value types the statement
quantifies over. -/
theorem idcCheck_iff_general (G : DAG V) (U X Y W : Finset V) (hXO : X ⊆ Uᶜ)
    (hY : Y ⊆ Uᶜ) (hWO : W ⊆ Uᶜ) (hYX : Disjoint Y X) (hYW : Disjoint Y W)
    (hXW : Disjoint X W) :
    Idc.idcCheck G U X Y W = true ↔
      ∀ (α : V → Type) [∀ v, Nonempty (α v)], Idc.IdentifiableCond G α Uᶜ X Y ∅ W := by
  constructor
  · intro h α _
    exact Idc.idcCheck_sound G U X Y W hXO hY hWO hYX hYW hXW h α
  · intro h
    by_contra hc
    have hE : ¬ Idc.idcCheck (exo G U) U X Y W = true := by
      rw [idcCheck_exo hXO hY hWO]
      exact hc
    rw [Idc.idcCheck_iff (exo G U) U X Y W (exo_root G U) hXO hY hWO hYX hYW hXW] at hE
    simp only [not_forall] at hE
    obtain ⟨α, hα, hni⟩ := hE
    have hinst : ∀ v, Nonempty (embedTypes G U α v) :=
      fun _ => ⟨fun w => Classical.choice (hα w.1)⟩
    exact hni (identifiableCond_exo_of_embed hXO hY (Finset.empty_subset _) hWO
      (@h (embedTypes G U α) hinst))

end A7

end PearlDoCalculus.ADMG
