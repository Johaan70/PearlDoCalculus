(* Phase V, unit V5, R7: two computation helpers of the corpus checker, with their
   correctness lemmas. [iter_fix] is MathComp's [iter] that stops early at a fixpoint
   (theorem [iter_fixE]); [reach_to A r B] lists the elements of a finite type from which
   the relation r reaches the list B (theorem [reach_toP], against MathComp's [connect]).
   Implementation choices for speed under vm_compute, not readings of a source
   (rocq/DEFINITIONS.md, reading 59). *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq path.
From mathcomp Require Import fintype fingraph.

Unset Printing Implicit Defensive.

Section IterFix.
Context {T : eqType} (f : T -> T).

(* [iter k f x], stopping as soon as f x = x. *)
Fixpoint iter_fix (k : nat) (x : T) : T :=
  if k is k'.+1 then (if f x == x then x else iter_fix k' (f x)) else x.

Lemma iter_fixpoint k x : f x = x -> iter k f x = x.
Proof. by move=> fx; elim: k => // k IH; rewrite iterS IH. Qed.

Theorem iter_fixE k x : iter_fix k x = iter k f x.
Proof.
elim: k x => [|k IH] x; first by [].
rewrite iterSr -IH /=.
by case: eqP => [fx | _] //; rewrite fx IH iter_fixpoint.
Qed.

End IterFix.

Section Reach.
Context {T : finType} (A : seq T) (r : rel T).
Hypothesis memA : forall a, a \in A.

(* One step: add every element with an r-edge into the current list. *)
Definition rstep (B : seq T) : seq T := [seq a <- A | (a \in B) || has (r a) B].

(* The elements from which r reaches B: |A| steps, stopping at a fixpoint. *)
Definition reach_to (B : seq T) : seq T := iter_fix rstep (size A) B.

Lemma mem_rstep B a : (a \in rstep B) = ((a \in B) || has (r a) B) && (a \in A).
Proof. exact: mem_filter. Qed.

Lemma rstep_sub B : {subset B <= rstep B}.
Proof. by move=> a aB; rewrite mem_rstep aB memA. Qed.

Lemma iter_sound k B a : a \in iter k rstep B -> exists2 b, b \in B & connect r a b.
Proof.
elim: k a => [|k IH] a.
  by move=> aB; exists a => //; exact: connect0.
rewrite iterS mem_rstep => /andP[/orP[/IH // | /hasP[c cI rac]] _].
have [b bB cb] := IH c cI.
by exists b => //; exact: connect_trans (connect1 rac) cb.
Qed.

Lemma iter_leq B k m : k <= m -> {subset iter k rstep B <= iter m rstep B}.
Proof.
move=> km a; rewrite -(subnK km); elim: (m - k) => [|d IH] // aI.
by rewrite addSn iterS; apply: rstep_sub; exact: IH aI.
Qed.

Lemma iter_path B a p : path r a p -> last a p \in B -> a \in iter (size p) rstep B.
Proof.
elim: p a => [|c p IH] a; first by move=> _ aB.
case/andP=> rac P L.
have -> : size (c :: p) = (size p).+1 by [].
rewrite iterS mem_rstep memA andbT; apply/orP; right; apply/hasP; exists c => //.
exact: (IH c P L).
Qed.

(* The reflection lemma: [reach_to B] holds the elements from which r reaches B. *)
Theorem reach_toP B a : reflect (exists2 b, b \in B & connect r a b) (a \in reach_to B).
Proof.
rewrite /reach_to iter_fixE; apply: (iffP idP); first exact: iter_sound.
case=> b bB /connectP[p P E]; subst b.
move: bB; case/shortenP: P => q Q U _ Lq.
have H : size (a :: q) <= size A := uniq_leq_size U (fun c _ => memA c).
exact: (iter_leq B _ _ (ltnW H) a (iter_path B a q Q Lq)).
Qed.

End Reach.
