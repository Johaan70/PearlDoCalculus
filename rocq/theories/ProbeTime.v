(* Temporary probe (R8 timing of the formula check), removed before the unit ends. Each
   number is the least timeout in seconds (of 1, 2, 4, ..., 128; 999 if none) within which
   the evaluation finished. *)
From PearlRocq Require Import CorpusFormat CorpusCheck CorpusSample ProbeData.
Ltac tmax X := first [ (timeout 1 (let v := eval vm_compute in X in idtac)); exact 1 | (timeout 2 (let v := eval vm_compute in X in idtac)); exact 2 | (timeout 4 (let v := eval vm_compute in X in idtac)); exact 4 | (timeout 8 (let v := eval vm_compute in X in idtac)); exact 8 | (timeout 16 (let v := eval vm_compute in X in idtac)); exact 16 | (timeout 32 (let v := eval vm_compute in X in idtac)); exact 32 | (timeout 64 (let v := eval vm_compute in X in idtac)); exact 64 | (timeout 128 (let v := eval vm_compute in X in idtac)); exact 128 | exact 999 ].
Definition setid (i : nat) (c : formula_case) : formula_case :=
  let '(_, g, X, Y, f, ms, e) := c in (i, g, X, Y, f, ms, e).
Definition renum (cs : seq formula_case) : seq formula_case :=
  map (fun p => setid p.1 p.2) (zip (iota 0 (size cs)) cs).
Definition dflt_case : formula_case := (0, (0, [::], [::]), [::], [::], fOne, [::], true).
Definition rep0 : seq formula_case := renum (nseq 200 (nth dflt_case Sample.formula_cases 0)).
Definition t0 : nat := ltac:(tmax (formula_fails 0 rep0)).
Definition rep1 : seq formula_case := renum (nseq 200 (nth dflt_case Sample.formula_cases 1)).
Definition t1 : nat := ltac:(tmax (formula_fails 0 rep1)).
Definition rep2 : seq formula_case := renum (nseq 200 (nth dflt_case Sample.formula_cases 2)).
Definition t2 : nat := ltac:(tmax (formula_fails 0 rep2)).
Definition rep3 : seq formula_case := renum (nseq 200 (nth dflt_case Sample.formula_cases 3)).
Definition t3 : nat := ltac:(tmax (formula_fails 0 rep3)).
Definition rep4 : seq formula_case := renum (nseq 200 (nth dflt_case Sample.formula_cases 4)).
Definition t4 : nat := ltac:(tmax (formula_fails 0 rep4)).
Definition rep5 : seq formula_case := renum (nseq 200 (nth dflt_case Sample.formula_cases 5)).
Definition t5 : nat := ltac:(tmax (formula_fails 0 rep5)).
Definition repT : seq formula_case := renum (flatten (nseq 100 Sample.formula_cases)).
Definition tT : nat := ltac:(tmax (formula_fails 0 repT)).
Definition tH0 : nat := ltac:(tmax (formula_fails 0 (take 1 pcases))).
Definition tH : nat := ltac:(tmax (formula_fails 0 pcases)).
Definition ok_all : bool := ltac:(let v := eval vm_compute in (formula_fails 0 (renum (nseq 3 (nth dflt_case Sample.formula_cases 0))) == [::]) in exact v).
Check (ltac:(let v := eval vm_compute in ([:: t0; t1; t2; t3; t4; t5; tT; tH0; tH], ok_all) in exact v) : bool).
