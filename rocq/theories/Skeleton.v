(* Phase V, unit V5, R0: the skeleton that the toolchain and the gate are tested on.
   It holds no definition of the formalization. *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq fintype bigop.
From mathcomp Require Import ssralg ssrnum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(* A sum over a finite type in a general number field: the kind of statement the
   formalization is made of. *)
Lemma skeleton_ok (R : numFieldType) (n : nat) :
  \sum_(i < n) (0 : R) = 0.
Proof. by rewrite big1. Qed.

(* R0 test: a deliberate error, to read back as an annotation. *)
Lemma deliberate_error : 1 + 1 = 3.
Proof. by []. Qed.
