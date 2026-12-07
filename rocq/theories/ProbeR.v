(* Temporary probe (R8), removed before the unit ends: the heavy cases pass. *)
From PearlRocq Require Import CorpusFormat CorpusCheck ProbeData.
Example pcases_ok : formula_fails 0 pcases = [::].
Proof. vm_compute. reflexivity. Qed.
