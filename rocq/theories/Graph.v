(* Phase V, unit V5, R2: directed graphs with latent vertices, kinship, acyclicity.
   Sources: rocq/SOURCES.md, sections R2.1-R2.3; readings in rocq/DEFINITIONS.md. *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq path.
From mathcomp Require Import fintype fingraph finset.

Unset Printing Implicit Defensive.

(* A directed graph on the vertices 'I_n, with a set of latent vertices.
   RERS Suppl. p. 1 (Section A.1): "A directed graph G(V) [...] the edge set consists
   of ordered pairs [...] if (a, b) ∈ E we write a → b"; RERS p. 344 (Section 2.1):
   "a DAG G with vertex set V ∪̇ L where L is the set of latent variables".
   [edge G a b] is the arrow a → b. R2 puts no condition on [latent]: paths and
   d-separation run over all vertices, latent ones included (DEFINITIONS.md, reading 36). *)
Record graph (n : nat) := Graph { edge : rel 'I_n; latent : {set 'I_n} }.
Arguments Graph {n}.
Arguments edge {n}.
Arguments latent {n}.

(* A list of two distinct elements has no repetition (a helper). *)
Lemma uniq2 {T : eqType} {x y : T} : x != y -> uniq [:: x; y].
Proof. by move=> xy; rewrite cons_uniq mem_seq1 xy. Qed.

Section Kinship.
Context {n : nat}.
Implicit Types (G : graph n) (A : {set 'I_n}).

(* The observed vertices: RERS p. 344, "vertex set V ∪̇ L", V = the complement of L. *)
Definition observed G : {set 'I_n} := ~: latent G.

(* Two vertices joined by an edge in either direction (Pearl09 p. 105: "a path is any
   consecutive sequence of edges"; SP08 p. 1945: "connected [...] by an edge"). *)
Definition adjacent G (u v : 'I_n) : bool := edge G u v || edge G v u.

(* Parents and children. Pearl09 p. 105: "an arrow X → Y designates X as a parent of Y
   and Y as a child of X"; RERS Suppl. p. 1: "If b → a then we say that b is a parent of
   a, and a is a child of b". *)
Definition pa G (v : 'I_n) : {set 'I_n} := [set u | edge G u v].
Definition ch G (v : 'I_n) : {set 'I_n} := [set w | edge G v w].

(* A directed path a → ··· → d (RERS Suppl. p. 1: "A path of the form a →···→ b is a
   directed path from a to b"; a path has distinct vertices, SP08 p. 1945, RERS Suppl.
   p. 1). The vertices after a are listed in p; at least one edge. *)
Definition directed_path G (a d : 'I_n) (p : seq 'I_n) : bool :=
  [&& p != [::], path (edge G) a p, uniq (a :: p) & last a p == d].

(* Ancestors, reflexively (RERS Suppl. pp. 1-2: "A vertex a is said to be an ancestor
   of a vertex d if either there is a directed path a →···→ d from a to d, or a = d";
   RERS p. 344: "every vertex is its own ancestor and descendant"; reading 3). Stated
   with MathComp's reflexive-transitive closure; [ancestorP] below is RERS's sentence. *)
Definition ancestor G (a d : 'I_n) : bool := connect (edge G) a d.

(* an_G(v) and de_G(v) (RERS Suppl. pp. 1-2; SP08 p. 1947, An(.)_G, De(.)_G). *)
Definition an G (v : 'I_n) : {set 'I_n} := [set a | ancestor G a v].
Definition de G (v : 'I_n) : {set 'I_n} := [set d | ancestor G v d].

(* For sets, "disjunctively" (RERS Suppl. p. 2: "an_G(A) = ⋃_{a∈A} an_G(a)"). *)
Definition an_set G A : {set 'I_n} := [set u | [exists a in A, ancestor G u a]].
Definition de_set G A : {set 'I_n} := [set u | [exists a in A, ancestor G a u]].

(* Acyclicity: no directed cycle. RERS Suppl. p. 1: "A directed acyclic graph (DAG) is
   subject to the restriction that there are no directed cycles v → ··· → v"; Suppl.
   p. 2: "A directed cycle is a path of the form v → ··· → w along with an edge w → v";
   Pearl09 p. 110: "acyclic (i.e., containing no directed cycles)". The path v → ··· → w
   has distinct vertices; with p = [::] it is the single vertex v, and the cycle is a
   loop v → v. *)
Definition acyclic G : Prop :=
  forall v p, ~~ [&& path (edge G) v p, uniq (v :: p) & edge G (last v p) v].

(* RERS's sentence for ancestors, as a theorem. *)
Lemma ancestorP G a d :
  reflect (a = d \/ exists p, directed_path G a d p) (ancestor G a d).
Proof.
apply: (iffP connectP) => [[p P ->] | [<- | [p /and4P[_ P _ /eqP <-]]]].
- case/shortenP: P => q Q U _.
  case: q Q U => [|v q] Q U; first by left.
  by right; exists (v :: q); rewrite /directed_path Q U eqxx.
- by exists [::].
- by exists p.
Qed.

Lemma in_an G v w : (w \in an G v) = ancestor G w v.
Proof. by rewrite /an inE. Qed.

Lemma in_de G v w : (w \in de G v) = ancestor G v w.
Proof. by rewrite /de inE. Qed.

Lemma acyclic_irrefl {G} : acyclic G -> forall v, ~~ edge G v v.
Proof.
move=> A v; apply/negP => e; move/negP: (A v [::]) => nX; apply: nX.
by apply/and3P; split.
Qed.

Lemma acyclic_asym {G u v} : acyclic G -> edge G u v -> ~~ edge G v u.
Proof.
move=> A uv; apply/negP => vu.
have uv' : u != v by apply: (contraTneq _ uv) => ->; exact: acyclic_irrefl A v.
move/negP: (A u [:: v]) => nX; apply: nX.
apply/and3P; split; last exact: vu.
  by rewrite /= uv.
exact: uniq2 uv'.
Qed.

Lemma adjacent_neq {G u v} : acyclic G -> adjacent G u v -> u != v.
Proof.
move=> A; apply: contraTneq => ->.
by rewrite /adjacent orbb; exact: acyclic_irrefl A v.
Qed.

End Kinship.
