(* Phase V, unit V5, R7: the graph (n, edges, latent) of a corpus case (rocq/CORPUS.md,
   section 2) as an R2 graph on 'I_n, with its edges tabulated once for speed under
   vm_compute ([cgraph_edge]: its edge relation is membership in the edge list); its sets
   of vertices as lists of 'I_n; and the d-separation and acyclicity answers on it, with
   their reflection lemmas against R2's definitions ([corpus_dsepP], [corpus_acyclicP]). *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq path.
From mathcomp Require Import fintype finset.
From PearlRocq Require Import Graph DSep DSepCheck DSepFast.

Unset Printing Implicit Defensive.

(* The adjacency table of the edge list es on 0, ..., n - 1. *)
Definition adj_table (n : nat) (es : seq (nat * nat)) : seq (seq bool) :=
  [seq [seq (a, b) \in es | b <- iota 0 n] | a <- iota 0 n].

Definition adj_rel (n : nat) (t : seq (seq bool)) : rel 'I_n :=
  fun u v => nth false (nth [::] t u) v.

(* The graph of a corpus case: the edge a -> b for each pair (a, b) of es (CORPUS.md,
   section 2; RERS p. 344, "a DAG G with vertex set V ∪̇ L"), the latent vertices those
   of L. *)
Definition cgraph (n : nat) (es : seq (nat * nat)) (L : seq nat) : graph n :=
  Graph (adj_rel n (adj_table n es)) [set v : 'I_n | nat_of_ord v \in L].

Theorem cgraph_edge n es L (u v : 'I_n) :
  edge (cgraph n es L) u v = ((nat_of_ord u, nat_of_ord v) \in es).
Proof.
change (nth false (nth [::] (adj_table n es) u) v = ((nat_of_ord u, nat_of_ord v) \in es)).
rewrite /adj_table (nth_map 0) ?size_iota ?ltn_ord // nth_iota ?ltn_ord //.
by rewrite (nth_map 0) ?size_iota ?ltn_ord // nth_iota ?ltn_ord.
Qed.

Lemma cgraph_latent n es L (v : 'I_n) :
  (v \in latent (cgraph n es L)) = (nat_of_ord v \in L).
Proof. exact: (in_set _ v). Qed.

(* The vertices of 'I_n whose number is in s (a corpus vertex set, all below n). *)
Definition ords (n : nat) (s : seq nat) : seq 'I_n := [seq v <- verts n | nat_of_ord v \in s].

Lemma mem_ords n s (v : 'I_n) : (v \in ords n s) = (nat_of_ord v \in s).
Proof. by rewrite mem_filter mem_verts andbT. Qed.

Lemma set_ords n s : [set v in ords n s] = [set v : 'I_n | nat_of_ord v \in s].
Proof. by apply/setP => v; rewrite !inE mem_ords. Qed.

(* The answer of a d-separation case (CORPUS.md, section 3). *)
Definition corpus_dsep (n : nat) (es : seq (nat * nat)) (L X Y Z : seq nat) : bool :=
  dsepf (cgraph n es L) (ords n X) (ords n Y) (ords n Z).

Theorem corpus_dsepP n es L X Y Z :
  reflect (dsep (cgraph n es L) [set v | nat_of_ord v \in X] [set v | nat_of_ord v \in Y]
                [set v | nat_of_ord v \in Z])
          (corpus_dsep n es L X Y Z).
Proof. rewrite -!set_ords; exact: dsepfP. Qed.

(* Acyclicity of a corpus graph (CORPUS.md, section 2: "no directed cycle"). *)
Definition corpus_acyclic (n : nat) (es : seq (nat * nat)) (L : seq nat) : bool :=
  acyclicb (cgraph n es L).

Theorem corpus_acyclicP n es L : reflect (acyclic (cgraph n es L)) (corpus_acyclic n es L).
Proof. exact: acyclicbP. Qed.
