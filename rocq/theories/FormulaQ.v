(* Phase V, unit V5, R8: the field operations of FormulaSem.v on Stdlib's rationals Q,
   used by the corpus check (CorpusCheck.v). Every operation returns a rational in lowest
   terms (Qred), which keeps the numbers small; q / 0 = 0 (CORPUS.md 5.3), as Q's own
   division gives. Equality is Q's equality of rationals (Qeq_bool). *)
From Stdlib Require Import BinNat BinInt QArith Qreduction.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From PearlRocq Require Import CorpusFormat FormulaSem.

Unset Printing Implicit Defensive.

Definition Q0 : Q := Qmake Z0 xH.
Definition Q1 : Q := Qmake (Zpos xH) xH.

(* The rationals as a record of field operations (CORPUS.md, section 1: "Arithmetic is
   exact (rational)"). *)
Definition Qops : fops Q :=
  FOps Q0 Q1 (fun a b => Qred (Qplus a b)) (fun a b => Qred (Qmult a b))
    (fun a b => Qred (Qdiv a b)) (fun a => Qeq_bool a Q0) Qeq_bool
    (fun a b => Qred (Qdiv (Qmake (Z.of_N a) xH) (Qmake (Z.of_N b) xH))).

(* A rational as the pair (numerator, denominator) of integers, in lowest terms. *)
Definition q_pair (q : Q) : Z * Z := let r := Qred q in (Qnum r, Zpos (Qden r)).

(* Names for CorpusCheck.v, which does not import QArith or ZArith (their scopes would
   hide MathComp's notations there). *)
Notation qnum := Q (only parsing).
Notation znum := Z (only parsing).
Notation z_of_nat := Z.of_nat (only parsing).
