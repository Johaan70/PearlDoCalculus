(* Temporary probe (R8 timing of the sample's formula cases), removed before the unit ends. *)
From PearlRocq Require Import CorpusFormat CorpusCheck CorpusSample.
Definition rep : seq formula_case := flatten (nseq 10 Sample.formula_cases).
Fail Timeout 1 Eval vm_compute in formula_fails 0 rep.
Fail Timeout 2 Eval vm_compute in formula_fails 0 rep.
Fail Timeout 4 Eval vm_compute in formula_fails 0 rep.
Fail Timeout 8 Eval vm_compute in formula_fails 0 rep.
Fail Timeout 16 Eval vm_compute in formula_fails 0 rep.
Fail Timeout 32 Eval vm_compute in formula_fails 0 rep.
Fail Timeout 64 Eval vm_compute in formula_fails 0 rep.
Fail Timeout 128 Eval vm_compute in formula_fails 0 rep.
