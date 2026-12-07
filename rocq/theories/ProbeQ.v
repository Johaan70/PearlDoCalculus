(* Temporary probe (R8 timing of the formula check), removed before the unit ends. *)
From PearlRocq Require Import CorpusFormat CorpusCheck ProbeData.
Fail Timeout 1 Eval vm_compute in formula_fails 0 pcases.
Fail Timeout 2 Eval vm_compute in formula_fails 0 pcases.
Fail Timeout 4 Eval vm_compute in formula_fails 0 pcases.
Fail Timeout 8 Eval vm_compute in formula_fails 0 pcases.
Fail Timeout 16 Eval vm_compute in formula_fails 0 pcases.
Fail Timeout 32 Eval vm_compute in formula_fails 0 pcases.
Fail Timeout 64 Eval vm_compute in formula_fails 0 pcases.
Fail Timeout 128 Eval vm_compute in formula_fails 0 pcases.
Fail Timeout 256 Eval vm_compute in formula_fails 0 pcases.
