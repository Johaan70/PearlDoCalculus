From PearlRocq Require Import CorpusFormat CorpusCheck.
From PearlCorpus Require Import CorpusData.
Definition failures := corpus_failures corpus_version corpus_counts corpus_controls dsep_cases id_cases formula_cases.
Eval vm_compute in corpus_counts.
Eval vm_compute in corpus_controls.
Eval vm_compute in failures.
(* The details are printed before the theorem, so that they appear when it fails. *)
From Stdlib Require Import ZArith.
Open Scope Z_scope.
Eval vm_compute in formula_details corpus_version corpus_counts corpus_controls dsep_cases id_cases formula_cases.
Theorem corpus_agrees : corpus_ok corpus_version corpus_counts corpus_controls dsep_cases id_cases formula_cases = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions corpus_agrees.
From Stdlib Require Import ZArith.
Open Scope Z_scope.
Eval vm_compute in formula_details corpus_version corpus_counts corpus_controls dsep_cases id_cases formula_cases.
