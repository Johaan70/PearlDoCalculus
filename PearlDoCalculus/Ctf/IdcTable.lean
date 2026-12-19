/-
Copyright (c) 2026 Johan. Released under Apache 2.0 license.
Authors: Johan, Claude
-/
module

public import PearlDoCalculus.Ctf.IdcMerged

/-!
# `idcStarM` with its subscripts in tables (phase 4b, unit C10)

`docs/design-phase4b.md`, section "C10". A subscript is a function `V → Option ℕ`, and the
algorithm returns subscripts as closures: every lookup in a minimized subscript computes the
ancestors again, and every lookup in a subscript that the step M rewrote runs the merges again.
Evaluated in Lean (`#eval`, check C5), `idcStarM` spends nearly all its time there.

This file evaluates the same algorithm on the vertices `Fin n` with every subscript copied into
a vector as soon as it is made (`tabGet (Vector.ofFn s)`), so that a lookup reads the vector. The
table of a subscript **is** the subscript (`tabGet_ofFn`), so each step is the library's own
step, and the results are equal, not only equivalent:

* `idcStarMT_eq`: `idcStarMT G U γ δ = idcStarM G U γ δ`, for every graph, latent set and query,
  with no hypothesis;
* `idcRunM_pair`: when the answer is NO, the pair that the run returns is `line5PairM G U γ δ`,
  the pair from which check C5 reads the class of the NO.

Tabled: the events of γ and δ at the start of each round and after S2, M and line 4
(`tabQ`), each event that M rewrites, at once (`rwAtomT`, `rwSeqT`), and the copies that are
the nodes of line 4's twin graph (`varsT`, computed once a round; `test4K`). The run
returns the answer and the line-5 pair together, so that a NO is not computed twice.

**Main results.** `tabGet_ofFn`, `tabQ_eq`, `varsT_eq`, `test4K_eq`, `mergeStepT_eq`, `idcRunMN`,
`idcRunM`, `idcStarMT`, `idcRunMN_spec`, `idcStarMT_eq`, `idcRunM_pair`.
-/

@[expose] public section

open PearlDoCalculus DAG DAG.CausalModel DoCalculus

namespace PearlDoCalculus.Ctf

variable {n : ℕ}

/-! ## Tables -/

/-- The subscript that a table holds. -/
def tabGet (t : Vector (Option ℕ) n) : SInterv (Fin n) := fun v => t[v]

/-- **The table of a subscript is the subscript.** -/
theorem tabGet_ofFn (s : SInterv (Fin n)) : tabGet (Vector.ofFn s) = s := by
  funext v
  simp [tabGet]

/-- An event with its subscript in a table. The table is a `let` inside a structure, so it is
computed once, when the event is made. -/
def tabAtom (a : SAtom (Fin n)) : SAtom (Fin n) :=
  let t := Vector.ofFn a.sub
  ⟨a.v, tabGet t, a.val⟩

theorem tabAtom_eq (a : SAtom (Fin n)) : tabAtom a = a := by
  simp [tabAtom, tabGet_ofFn]

/-- A query with its subscripts in tables. -/
def tabQ (q : SQuery (Fin n)) : SQuery (Fin n) := q.map tabAtom

theorem tabQ_eq (q : SQuery (Fin n)) : tabQ q = q := by
  simp [tabQ, funext tabAtom_eq]

/-- A copy with its subscript in a table. -/
def tabCopy (k : Fin n × SInterv (Fin n)) : Fin n × SInterv (Fin n) :=
  let t := Vector.ofFn k.2
  (k.1, tabGet t)

theorem tabCopy_eq (k : Fin n × SInterv (Fin n)) : tabCopy k = k := by
  simp [tabCopy, tabGet_ofFn]

/-! ## The steps, with tables -/

section Defs

variable (G : DAG (Fin n)) (U : Finset (Fin n))

/-- `rwAtom`, the rewritten event in a table. -/
def rwAtomT (E : SQuery (Fin n)) (a : SAtom (Fin n)) : SAtom (Fin n) :=
  let b := tabAtom ⟨a.v, rwSub G U E a, a.val⟩
  if a.sub a.v = none ∧ mergedN G E (Fintype.card (Fin n)) a.v a.sub b.sub = true then b else a

/-- `rwSeq`, with each rewritten event in a table. -/
def rwSeqT (fixed : SQuery (Fin n)) : SQuery (Fin n) → SQuery (Fin n) → SQuery (Fin n)
  | done, [] => done
  | done, e :: rest => rwSeqT fixed (done ++ [rwAtomT G U (fixed ++ done ++ rest) e]) rest

/-- `mergeStep`, with each rewritten event in a table. -/
def mergeStepT (γ δ : SQuery (Fin n)) : SQuery (Fin n) × SQuery (Fin n) :=
  let δ₁ := rwSeqT G U [] [] δ
  let γ₁ := rwSeqT G U δ₁ [] γ
  let δa := δ₁.filter (linkedA G γ₁ δ₁)
  if Disjoint (SQuery.reads G (γ₁ ++ δa))
      (SQuery.reads G (δ₁.filter fun e => !linkedA G γ₁ δ₁ e)) then (γ₁, δa)
  else (γ₁, δ₁)

/-- `vars`, with each copy in a table. -/
def varsT (q : SQuery (Fin n)) : Finset (Fin n × SInterv (Fin n)) :=
  ((qvars G q).map fun x => tabCopy (x.1, x.2.1)).toFinset.biUnion fun k =>
    ((ancCut G k.2.dom k.1).filter fun w => w ∉ U ∧ k.2 w = none).image
      fun w => tabCopy (w, minimize G k.2 w)

/-- `test4`, with the copies that are the nodes of its twin graph given as `K`. -/
def test4K (K : Finset (Fin n × SInterv (Fin n))) (γ δ : SQuery (Fin n)) (e : SAtom (Fin n)) :
    Bool :=
  if hc : copyOf G e ∈ K then
    decide (e.sub e.v = none) && decide (copyOf G e ∉ γ.copies G) &&
      Computable.dsepSetB (cutOut (twinG G U K) {.inl ⟨_, hc⟩})
        (tSet (subSet K ((δ.copies G).erase (copyOf G e))))
        (tSet (subSet K (γ.copies G \ (δ.copies G).erase (copyOf G e))))
        {.inl ⟨_, hc⟩}
  else false

/-- **The run of `idcStarM` with tables**, with fuel: the answer, and for a NO the pair that
line 5 received (for a YES from lines 1 to 3, two empty lists). -/
def idcRunMN : ℕ → SQuery (Fin n) → SQuery (Fin n) → Bool × SQuery (Fin n) × SQuery (Fin n)
  | 0, γ, δ =>
    if zeroQ G U δ then (true, [], []) else
      let γ' := tabQ (dropImplied G U γ δ)
      if zeroQ G U (γ' ++ δ) || γ'.isEmpty then (true, [], []) else
        let p := mergeStepT G U γ' δ
        (line5A G U p.1 p.2, p)
  | m + 1, γ, δ =>
    if zeroQ G U δ then (true, [], []) else
      let γ' := tabQ (dropImplied G U γ δ)
      if zeroQ G U (γ' ++ δ) || γ'.isEmpty then (true, [], []) else
        let p := mergeStepT G U γ' δ
        let K := varsT G U (p.1 ++ p.2)
        match p.2.find? (test4K G U K p.1 p.2) with
        | some e =>
          let s := step4 G p.1 p.2 e
          idcRunMN m (tabQ s.1) (tabQ s.2)
        | none => (line5A G U p.1 p.2, p)

/-- **The run of `idcStarM` with tables.** -/
def idcRunM (γ δ : SQuery (Fin n)) : Bool × SQuery (Fin n) × SQuery (Fin n) :=
  idcRunMN G U δ.length (tabQ γ) (tabQ δ)

/-- **`idcStarM` with tables**: the answer of the run. -/
def idcStarMT (γ δ : SQuery (Fin n)) : Bool := (idcRunM G U γ δ).1

end Defs

/-! ## Each step is the library's -/

section Eq

variable (G : DAG (Fin n)) (U : Finset (Fin n))

theorem rwAtomT_eq (E : SQuery (Fin n)) (a : SAtom (Fin n)) :
    rwAtomT G U E a = rwAtom G U E a := by
  simp only [rwAtomT, rwAtom, tabAtom_eq]

theorem rwSeqT_eq (fixed : SQuery (Fin n)) : ∀ done todo : SQuery (Fin n),
    rwSeqT G U fixed done todo = rwSeq G U fixed done todo
  | _, [] => rfl
  | done, e :: rest => by rw [rwSeqT, rwSeq, rwAtomT_eq, rwSeqT_eq fixed _ rest]

theorem mergeStepT_eq (γ δ : SQuery (Fin n)) : mergeStepT G U γ δ = mergeStep G U γ δ := by
  simp only [mergeStepT, mergeStep, rwSeqT_eq]

theorem varsT_eq (q : SQuery (Fin n)) : varsT G U q = vars G U q := by
  simp only [varsT, vars, tabCopy_eq]

/-- **The test on the tabled copies is `test4`.** -/
theorem test4K_eq (γ δ : SQuery (Fin n)) :
    test4K G U (varsT G U (γ ++ δ)) γ δ = test4 G U γ δ := by
  rw [varsT_eq]
  rfl

/-- **The run with tables gives `idcStarMN`'s answer, and for a NO its line-5 pair.** -/
theorem idcRunMN_spec : ∀ (m : ℕ) (γ δ : SQuery (Fin n)),
    (idcRunMN G U m γ δ).1 = idcStarMN G U m γ δ ∧
      (idcStarMN G U m γ δ = false → (idcRunMN G U m γ δ).2 = line5PairMN G U m γ δ)
  | 0, γ, δ => by
    simp only [idcRunMN, idcStarMN, line5PairMN, tabQ_eq, mergeStepT_eq]
    cases zeroQ G U δ <;> cases zeroQ G U (dropImplied G U γ δ ++ δ) <;>
      cases (dropImplied G U γ δ).isEmpty <;> simp
  | m + 1, γ, δ => by
    simp only [idcRunMN, idcStarMN, line5PairMN, tabQ_eq, mergeStepT_eq, test4K_eq]
    generalize (mergeStep G U (dropImplied G U γ δ) δ).2.find?
      (test4 G U (mergeStep G U (dropImplied G U γ δ) δ).1
        (mergeStep G U (dropImplied G U γ δ) δ).2) = o
    cases zeroQ G U δ <;> cases zeroQ G U (dropImplied G U γ δ ++ δ) <;>
      cases (dropImplied G U γ δ).isEmpty <;> try simp
    cases o with
    | some e => exact idcRunMN_spec m _ _
    | none => simp

/-- **The tabled function is `idcStarM`**, on every input. -/
theorem idcStarMT_eq (γ δ : SQuery (Fin n)) : idcStarMT G U γ δ = idcStarM G U γ δ := by
  simp only [idcStarMT, idcRunM, idcStarM, tabQ_eq]
  exact (idcRunMN_spec G U _ _ _).1

/-- **For a NO, the run returns the pair that line 5 of `idcStarM` receives.** -/
theorem idcRunM_pair {γ δ : SQuery (Fin n)} (h : idcStarM G U γ δ = false) :
    (idcRunM G U γ δ).2 = line5PairM G U γ δ := by
  simp only [idcRunM, line5PairM, tabQ_eq]
  exact (idcRunMN_spec G U _ _ _).2 h

end Eq

end PearlDoCalculus.Ctf
