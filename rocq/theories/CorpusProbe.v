(* Temporary probe (R7 timing and printing), removed before the unit ends. *)
From PearlRocq Require Import CorpusFormat CorpusCheck ProbeData.
Definition probe_failures := corpus_failures corpus_version corpus_counts corpus_controls dsep_cases id_cases formula_cases.
Check (ltac:(let v := eval vm_compute in probe_failures in exact v) : nat).
