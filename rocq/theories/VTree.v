(* Phase V, unit V5, R8: value trees, the tables of the corpus check. A function of the
   values of a list of vertices with the cardinalities cs is stored as a tree whose level
   k branches on the value of the k-th vertex; reading the value at a list of values
   ([vget]) walks one branch, which is cheap under vm_compute, where a flat table would
   be read by a unary index. [vbuild] tabulates a function ([vget_build]); [vupd] changes
   the value at one path ([vget_upd]). Lemmas of finite combinatorics, not readings of a
   source; the corpus semantics that use them are in FormulaSem.v. *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.

Unset Printing Implicit Defensive.

Inductive vtree (A : Type) : Type :=
| VLeaf : A -> vtree A
| VNode : seq (vtree A) -> vtree A.
Arguments VLeaf {A}.
Arguments VNode {A}.

Definition vnil {A} : vtree A := VNode [::].
Definition vleaf {A} (d : A) (t : vtree A) : A := if t is VLeaf a then a else d.
Definition vkids {A} (t : vtree A) : seq (vtree A) := if t is VNode ts then ts else [::].

(* The value at the path p (the values of the vertices, in order); d where the tree has
   no value. *)
Fixpoint vget {A} (d : A) (p : seq nat) (t : vtree A) {struct p} : A :=
  if p is i :: p' then vget d p' (nth vnil (vkids t) i) else vleaf d t.

(* The table of g over all value lists with the cardinalities cs. *)
Fixpoint vbuild {A} (cs : seq nat) (g : seq nat -> A) {struct cs} : vtree A :=
  if cs is c :: cs' then VNode [seq vbuild cs' (fun q => g (i :: q)) | i <- iota 0 c]
  else VLeaf (g [::]).

(* The tree t with the value at the path p replaced by h of it. *)
Fixpoint vupd {A} (d : A) (h : A -> A) (p : seq nat) (t : vtree A) {struct p} : vtree A :=
  if p is i :: p' then
    VNode (set_nth vnil (vkids t) i (vupd d h p' (nth vnil (vkids t) i)))
  else VLeaf (h (vleaf d t)).

Lemma vget_vnil {A} (d : A) p : vget d p vnil = d.
Proof. by elim: p => [|i p IH] //=; rewrite nth_nil. Qed.

Lemma vget_build {A} (d : A) cs (g : seq nat -> A) p :
  all2 (fun a b => a < b) p cs -> vget d p (vbuild cs g) = g p.
Proof.
elim: cs g p => [|c cs IH] g [|i p] //= /andP [ic H].
rewrite (nth_map 0) ?size_iota // nth_iota // add0n.
by rewrite IH.
Qed.

Lemma vget_upd {A} (d : A) (h : A -> A) p q t :
  size q = size p -> vget d p (vupd d h q t) = if q == p then h (vget d p t) else vget d p t.
Proof.
elim: p q t => [|i p IH] [|j q] t /=.
- by rewrite eqxx.
- by [].
- by [].
- move=> /succn_inj S; rewrite nth_set_nth /= eqseq_cons.
  case: (i =P j) => [<- | ij] /=; first by rewrite eqxx /= IH.
  have -> : (j == i) = false by apply/negbTE/eqP => E; apply: ij; rewrite E.
  by [].
Qed.
