(* Phase V, unit V5, R7: a faster run of R6's ID check, proved equal to it
   ([id_case_fastE]: [id_case_fast g X Y = id_case_check g X Y] for every graph and sets).
   Three changes, none of them in the algorithm: the relations of the mixed graph are
   tabulated once ([rtable], [rlookup]); every closure stops at its fixpoint
   ([closure_f], Reach.v [iter_fix]); and each step computes An(Y), An(Y)_{G_X̄}, C(G \ X)
   and C(G) once ([id_step_f], with let-bindings that vm_compute evaluates once). The
   proof: [id_step_f] equals R6's [id_step] (IdAlgorithm.v) on a graph with the same
   relations ([id_step_fE]), hence so do the recursions ([ID_fE]). Implementation
   choices, not readings (rocq/DEFINITIONS.md, reading 61). *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq path.
From PearlRocq Require Import MixedGraph IdAlgorithm Reach.

Unset Printing Implicit Defensive.

(* The table of a relation on 0, ..., n - 1, and the lookup that uses it there. *)
Definition rtable (n : nat) (r : rel nat) : seq (seq bool) :=
  [seq [seq r a b | b <- iota 0 n] | a <- iota 0 n].

Definition rlookup (n : nat) (t : seq (seq bool)) (r : rel nat) : rel nat :=
  fun a b => if (a < n) && (b < n) then nth false (nth [::] t a) b else r a b.

Lemma rlookupE n r a b : rlookup n (rtable n r) r a b = r a b.
Proof.
rewrite /rlookup; case: ifP => // /andP[an bn].
rewrite /rtable (nth_map 0) ?size_iota // nth_iota //.
by rewrite (nth_map 0) ?size_iota // nth_iota.
Qed.

(* The mixed graph G with both relations tabulated on 0, ..., n - 1. *)
Definition fast_mgraph (n : nat) (G : mgraph) : mgraph :=
  MGraph (rlookup n (rtable n (dir G)) (dir G)) (rlookup n (rtable n (bi G)) (bi G)).

Lemma fast_dir n G : dir (fast_mgraph n G) =2 dir G.
Proof. by move=> a b; exact: rlookupE. Qed.

Lemma fast_bi n G : bi (fast_mgraph n G) =2 bi G.
Proof. by move=> a b; exact: rlookupE. Qed.

(* MixedGraph.v's [closure], stopping at the fixpoint. *)
Definition closure_f (V : seq nat) (r : rel nat) (Ss : seq nat) : seq nat :=
  iter_fix (cl_step V r) (size V) [seq a <- V | a \in Ss].

Lemma closure_fE V r Ss : closure_f V r Ss = closure V r Ss.
Proof. exact: iter_fixE. Qed.

(* [closure] depends on the values of its relation only. *)
Lemma closure_eq V r r' Ss : r =2 r' -> closure V r Ss = closure V r' Ss.
Proof.
move=> E; rewrite /closure.
have Es : cl_step V r =1 cl_step V r'.
  move=> T; rewrite /cl_step; apply: eq_filter => a /=; congr (_ || _).
  by apply: eq_has => b; rewrite /rin E.
elim: (size V) => [//|k IH]; rewrite !iterS IH; exact: Es.
Qed.

(* An(Y)_{G_V} and C(G_V), computed with [closure_f]. *)
Definition An_f (G : mgraph) (V Y : seq nat) : seq nat := closure_f V (dir G) Y.

Definition C_f (G : mgraph) (V : seq nat) : seq (seq nat) :=
  undup [seq closure_f V (sib G) [:: v] | v <- V].

(* One step of ID (SP08 Fig. 4), as R6's [id_step], each set computed once. *)
Definition id_step_f (G : mgraph) (V X Y : seq nat) : nat * outcome :=
  if X == [::] then (1, Returns) else
  let A := An_f G V Y in
  if has (fun v => v \notin A) V then (2, Calls [:: (A, [seq x <- X | x \in A], Y)]) else
  let Ab := An_f (bar G X) V Y in
  let W := [seq v <- V | (v \notin X) && (v \notin Ab)] in
  if W != [::] then (3, Calls [:: (V, X ++ W, Y)]) else
  let CX := C_f G (diff V X) in
  if 1 < size CX then (4, Calls [seq (V, diff V s, s) | s <- CX]) else
  let CV := C_f G V in
  if size CV <= 1 then (5, Fails) else
  let Sx := head [::] CX in
  if Sx \in CV then (6, Returns) else
  let Sx' := above CV Sx in
  (7, Calls [:: (Sx', [seq x <- X | x \in Sx'], Y)]).
Arguments id_step_f : simpl never.

Fixpoint ID_f (k : nat) (G : mgraph) (V X Y : seq nat) : option bool :=
  if k is k'.+1 then
    match (id_step_f G V X Y).2 with
    | Returns => Some true
    | Fails => Some false
    | Calls cs => all_some [seq ID_f k' G c.1.1 c.1.2 c.2 | c <- cs]
    end
  else None.

Lemma ID_f_S k G V X Y : ID_f k.+1 G V X Y =
  match (id_step_f G V X Y).2 with
  | Returns => Some true
  | Fails => Some false
  | Calls cs => all_some [seq ID_f k G c.1.1 c.1.2 c.2 | c <- cs]
  end.
Proof. by []. Qed.

Section Related.
(* Two mixed graphs with the same relations. *)
Variables (G G' : mgraph).
Hypotheses (Ed : dir G =2 dir G') (Eb : bi G =2 bi G').

Lemma An_fE V Y : An_f G V Y = An G' V Y.
Proof. by rewrite /An_f closure_fE /An (closure_eq _ _ _ _ Ed). Qed.

Lemma bar_dirE X : dir (bar G X) =2 dir (bar G' X).
Proof. by move=> a b /=; rewrite Ed. Qed.

Lemma An_f_barE X V Y : An_f (bar G X) V Y = An (bar G' X) V Y.
Proof. by rewrite /An_f closure_fE /An (closure_eq _ _ _ _ (bar_dirE X)). Qed.

Lemma sibE : sib G =2 sib G'.
Proof. by move=> a b; rewrite /sib !Eb. Qed.

Lemma C_fE V : C_f G V = C G' V.
Proof.
rewrite /C_f /C /ccomps; congr undup; apply: eq_map => v /=.
by rewrite closure_fE (closure_eq _ _ _ _ sibE).
Qed.

Lemma id_step_fE V X Y : id_step_f G V X Y = id_step G' V X Y.
Proof.
rewrite /id_step_f /id_step /W_of /S'_of /S_of An_fE An_f_barE !C_fE.
by [].
Qed.

Theorem ID_fE k V X Y : ID_f k G V X Y = ID k G' V X Y.
Proof.
elim: k V X Y => [//|k IH] V X Y.
rewrite ID_f_S ID_S id_step_fE.
case: (id_step G' V X Y).2 => // cs.
by congr all_some; apply: eq_map => c; exact: IH.
Qed.

End Related.

(* The ID case of the corpus (CORPUS.md, section 4), as R6's [id_case_check]: None when
   a latent vertex has a parent (reading 79). *)
Definition id_case_fast (g : nat * seq (nat * nat) * seq nat) (X Y : seq nat)
    : option bool :=
  let: (n, es, L) := g in
  if latent_exogenousb es L then
    Some (ID_f (fuel (observed_of n L)) (fast_mgraph n (projection es L)) (observed_of n L)
            X Y == Some true)
  else None.

Theorem id_case_fastE g X Y : id_case_fast g X Y = id_case_check g X Y.
Proof.
case: g => [[n es] L].
change ((if latent_exogenousb es L then
           Some (ID_f (fuel (observed_of n L)) (fast_mgraph n (projection es L))
                   (observed_of n L) X Y == Some true)
         else None)
        = (if latent_exogenousb es L then
             Some (ID (fuel (observed_of n L)) (projection es L) (observed_of n L) X Y
                     == Some true)
           else None)).
by rewrite (ID_fE _ _ (fast_dir n _) (fast_bi n _)).
Qed.
