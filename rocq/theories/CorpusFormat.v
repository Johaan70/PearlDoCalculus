(* Phase V, unit V5, R7: the types of the corpus format, rocq/CORPUS.md, section 6 (format
   version 2). The corpus file rocq/theories/CorpusData.v, written by the Lean side,
   imports this file and uses these names. Plain data: natural numbers, Booleans, lists,
   pairs, and one inductive type for formulas. A tuple (a, b, c) is ((a, b), c). *)
From mathcomp Require Export ssreflect ssrfun ssrbool eqtype ssrnat seq.

Unset Printing Implicit Defensive.

(* A graph (n, edges, latent): CORPUS.md, section 2; the latent vertices are the
   background variables U of SP08 Def. 1 (p. 1943), the others its V. *)
Definition graph : Type := (nat * seq (nat * nat) * seq nat)%type.

(* A d-separation case (id, g, X, Y, Z, expected): CORPUS.md, section 3 (Pearl09 Def. 1,
   p. 106). *)
Definition dsep_case : Type := (nat * graph * seq nat * seq nat * seq nat * bool)%type.

(* An ID case (id, g, X, Y, expected): CORPUS.md, section 4 (SP08 Fig. 4, p. 1952). *)
Definition id_case : Type := (nat * graph * seq nat * seq nat * bool)%type.

(* A rational (num, den), den >= 1: CORPUS.md, section 1. *)
Definition rational : Type := (nat * nat)%type.

(* A model (card, laws, tables) of a graph: CORPUS.md, section 5.2 (SP08 Def. 1,
   p. 1943, with finite value sets). *)
Definition model : Type := (seq nat * seq (seq rational) * seq (seq nat))%type.

(* A formula: CORPUS.md, section 5.1. fP Ys Zs Xs is P(Ys | Zs, do(Xs)); fSum Vs a is
   the sum over the values of Vs (SP08 p. 1952, the expressions that ID returns; Pearl09
   eq. (25), p. 115). *)
Inductive formula : Type :=
| fOne : formula
| fP : seq nat -> seq nat -> seq nat -> formula
| fMul : formula -> formula -> formula
| fDiv : formula -> formula -> formula
| fSum : seq nat -> formula -> formula.

(* A formula case (id, g, X, Y, f, models, expected): CORPUS.md, section 5.4. *)
Definition formula_case : Type :=
  (nat * graph * seq nat * seq nat * formula * seq model * bool)%type.
