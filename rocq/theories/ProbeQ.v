(* Temporary probe (R8 timing of rational arithmetic), removed before the unit ends. *)
From PearlRocq Require Import CorpusSample.
From Stdlib Require Import QArith Qreduction.
Definition xa : Q := Qmake (Zpos 34359738337%positive) 34359738319%positive.
Definition xb : Q := Qmake (Zpos 34359738307%positive) 34359738299%positive.
Fixpoint rep (k : nat) (acc : Q) : Q :=
  match k with O => acc | S k1 => rep k1 (Qred (Qplus (Qred (Qmult xa xb)) acc)) end.
Fail Timeout 1 Eval vm_compute in Qden (rep 10000 (Qmake 0 1)).
Fail Timeout 2 Eval vm_compute in Qden (rep 10000 (Qmake 0 1)).
Fail Timeout 4 Eval vm_compute in Qden (rep 10000 (Qmake 0 1)).
Fail Timeout 8 Eval vm_compute in Qden (rep 10000 (Qmake 0 1)).
Fail Timeout 16 Eval vm_compute in Qden (rep 10000 (Qmake 0 1)).
Fail Timeout 32 Eval vm_compute in Qden (rep 10000 (Qmake 0 1)).
Fail Timeout 64 Eval vm_compute in Qden (rep 10000 (Qmake 0 1)).
Fail Timeout 128 Eval vm_compute in Qden (rep 10000 (Qmake 0 1)).
