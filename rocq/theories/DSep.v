(* Phase V, unit V5, R2: paths, colliders, blocking and d-separation (Pearl09 Def. 1),
   with sanity theorems on the chain, the fork and the collider.
   Sources: rocq/SOURCES.md, sections R2.4-R2.7; readings in rocq/DEFINITIONS.md. *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq path.
From mathcomp Require Import fintype fingraph finset.
From PearlRocq Require Import Graph.

Unset Printing Implicit Defensive.

(* An interior vertex of a path, with the arrowheads that the edges before and after it
   on the path have at it. RERS Suppl. p. 2: "A non-endpoint vertex z on a path is a
   collider on the path if the edges preceding and succeeding z on the path both have an
   arrowhead at z". *)
Record node (n : nat) :=
  Node { arrowhead_before : bool; node_vertex : 'I_n; arrowhead_after : bool }.
Arguments Node {n}.
Arguments arrowhead_before {n}.
Arguments node_vertex {n}.
Arguments arrowhead_after {n}.

Section Paths.
Context {n : nat}.
Implicit Types (G : graph n) (S X Y : {set 'I_n}) (p : seq (bool * 'I_n)).

(* A path from x is written as its steps: (d, v) goes from the previous vertex u to v
   along the edge u → v when d = true, and along the edge u ← v when d = false. The
   direction of each edge is part of the path (Pearl09 p. 105: "A “path” is any
   consecutive sequence of edges"; RERS Suppl. p. 1: "it is necessary to specify a path
   as a sequence of edges rather than vertices"). [steps_ok G u p]: every step is an
   edge of G. *)
Fixpoint steps_ok G (u : 'I_n) p : bool :=
  if p is (d, v) :: p' then (if d then edge G u v else edge G v u) && steps_ok G v p'
  else true.

(* A path from x to y: SP08 p. 1945, "a sequence of distinct nodes where each node is
   connected to the next in the sequence by an edge"; RERS Suppl. p. 1, "a sequence of
   distinct, adjacent edges [...] between distinct vertices". At least one edge; the
   vertices x, v_1, ..., v_k = y are pairwise distinct (reading 5). *)
Definition simple_path G (x y : 'I_n) p : bool :=
  [&& p != [::], steps_ok G x p, uniq (x :: map snd p) & last x (map snd p) == y].

(* The interior vertices of a path, in order, with their arrowheads. At v_i the edge
   before has its arrowhead at v_i when it is v_{i-1} → v_i (d_i = true), the edge after
   when it is v_i ← v_{i+1} (d_{i+1} = false). Endpoints are not listed (reading 6). *)
Fixpoint interior p : seq (node n) :=
  if p is (d1, v) :: p' then
    (if p' is (d2, _) :: _ then Node d1 v (~~ d2) :: interior p' else [::])
  else [::].

(* Collider ("collision node", Pearl09 p. 106): both edges have an arrowhead at it
   (RERS Suppl. p. 2, "→ z ←"). A non-collider ("arrow-emitting node", Pearl09 p. 106;
   RERS Suppl. p. 2, "← z →, ← z ←, → z →") is an interior vertex that is not one. *)
Definition collider (t : node n) : bool := arrowhead_before t && arrowhead_after t.

(* Blocking, Pearl09 Def. 1, p. 106: "A set S of nodes is said to block a path p if
   either (i) p contains at least one arrow-emitting node that is in S, or (ii) p
   contains at least one collision node that is outside S and has no descendant in S."
   Descendants are reflexive (reading 4): "no descendant in S" is De(M)_G ∩ S = ∅,
   SP08 Def. 4, p. 1945. *)
Definition blocks G S p : bool :=
  has (fun t => ~~ collider t && (node_vertex t \in S)) (interior p)
  || has (fun t => [&& collider t, node_vertex t \notin S
                     & de G (node_vertex t) :&: S == set0]) (interior p).

(* Pearl09 Def. 1, p. 106: "If S blocks all paths from X to Y, it is said to
   “d-separate X and Y”", for two vertices x and y. *)
Definition dsep_vertices G (x y : 'I_n) S : Prop :=
  forall p, simple_path G x y p -> blocks G S p.

(* The set form, SP08 Def. 4, p. 1945: "Two sets X, Y are said to be d-separated given
   Z in G if all paths from X to Y in G are d-separated by Z"; RERS Suppl. p. 3: "Sets A
   and B are said to be m-separated given C, if for all a, b, with a ∈ A and b ∈ B, a
   and b are m-separated given C" (reading 8). *)
Definition dsep G X Y S : Prop :=
  forall x y, x \in X -> y \in Y -> dsep_vertices G x y S.

(* SP08 Def. 4, p. 1945: "Paths or sets which are not d-separated are said to be
   d-connected." *)
Definition dconnected G X Y S : Prop := ~ dsep G X Y S.

(* Helpers on steps and short paths. *)

Lemma step_adjacent {G d u v} :
  (if d then edge G u v else edge G v u) -> adjacent G u v.
Proof. by case: d => /= e; rewrite /adjacent e ?orbT. Qed.

Lemma step_dir {G d u v} :
  acyclic G -> (if d then edge G u v else edge G v u) -> d = edge G u v.
Proof.
move=> A; case: d => /= e; first by rewrite e.
by rewrite (negbTE (acyclic_asym A e)).
Qed.

Lemma simple_path1 {G a b} d :
  uniq [:: a; b] -> (if d then edge G a b else edge G b a) ->
  simple_path G a b [:: (d, b)].
Proof.
move=> U e; apply/and4P; split.
- by [].
- by rewrite /= e.
- exact: U.
- by apply/eqP.
Qed.

Lemma simple_path2 {G a b c} d1 d2 :
  uniq [:: a; b; c] ->
  (if d1 then edge G a b else edge G b a) ->
  (if d2 then edge G b c else edge G c b) ->
  simple_path G a c [:: (d1, b); (d2, c)].
Proof.
move=> U e1 e2; apply/and4P; split.
- by [].
- by rewrite /= e1 e2.
- exact: U.
- by apply/eqP.
Qed.

Lemma blocks_noncollider {G S p t q} :
  interior p = t :: q -> ~~ collider t -> node_vertex t \in S -> blocks G S p.
Proof.
move=> ip nc tS; rewrite /blocks ip; apply/orP; left.
by apply/orP; left; apply/andP; split; [exact: nc | exact: tS].
Qed.

Lemma blocks_collider {G S p t q} :
  interior p = t :: q -> collider t -> node_vertex t \notin S ->
  de G (node_vertex t) :&: S == set0 -> blocks G S p.
Proof.
move=> ip c tS dS; rewrite /blocks ip; apply/orP; right.
by apply/orP; left; apply/and3P; split; [exact: c | exact: tS | exact: dS].
Qed.

(* Blocking of a path with one interior vertex. *)
Lemma blocks_pair G S b c d1 d2 :
  blocks G S [:: (d1, b); (d2, c)] =
  (~~ (d1 && ~~ d2) && (b \in S)) || [&& d1 && ~~ d2, b \notin S & de G b :&: S == set0].
Proof.
have ip : interior [:: (d1, b); (d2, c)] = [:: Node d1 b (~~ d2)] by [].
by rewrite /blocks ip !has_seq1.
Qed.

(* Every path from a to c passes through b when a's only neighbour is b and b's only
   neighbours are a and c. *)
Section ThreeVertices.
Context {G : graph n} {a b c : 'I_n}.
Hypothesis A : acyclic G.
Hypothesis adj_a : forall v, adjacent G a v = (v == b).
Hypothesis adj_b : forall v, adjacent G b v = (v == a) || (v == c).

Lemma path_via_b p : simple_path G a c p ->
  exists q, interior p = Node (edge G a b) b (~~ edge G b c) :: q.
Proof.
have bc : b != c by apply: (adjacent_neq A); rewrite adj_b eqxx orbT.
case: p => [|[d1 v] p]; first by case/and4P.
case/and4P=> _ W U L.
have /andP[e1 W1] : (if d1 then edge G a v else edge G v a) && steps_ok G v p := W.
clear W.
have vb : v = b by apply/eqP; rewrite -adj_a; exact: step_adjacent e1.
subst v.
case: p W1 U L => [|[d2 w] p] W1 U L.
  by move: bc; rewrite (eqP (L : b == c)) eqxx.
have /andP[e2 _] : (if d2 then edge G b w else edge G w b) && steps_ok G w p := W1.
have /andP[U1 _] : (a \notin [:: b, w & map snd p]) && uniq [:: b, w & map snd p] := U.
have : adjacent G b w := step_adjacent e2.
rewrite adj_b => /orP[/eqP wa | /eqP wc].
  by move: U1; rewrite wa in_cons mem_head orbT.
subst w; exists (interior ((d2, c) :: p)).
by rewrite (step_dir A e1) (step_dir A e2).
Qed.

End ThreeVertices.

(* Adjacent vertices are never d-separated: the edge between them is a path without
   interior vertices, which no set blocks. *)
Theorem adjacent_dconnected G X Y S a b :
  acyclic G -> adjacent G a b -> a \in X -> b \in Y -> dconnected G X Y S.
Proof.
move=> A ab aX bY H; have U := uniq2 (adjacent_neq A ab).
case/orP: ab => e.
  by have := H a b aX bY _ (simple_path1 true U e).
by have := H a b aX bY _ (simple_path1 false U e).
Qed.

(* The chain a → b → c: d-connected given any S without b, ... *)
Theorem chain_dconnected G S a b c :
  uniq [:: a; b; c] -> edge G a b -> edge G b c -> b \notin S ->
  dconnected G [set a] [set c] S.
Proof.
move=> U ab bc bS /(_ a c (set11 a) (set11 c) _ (simple_path2 true true U ab bc)).
by rewrite blocks_pair (negbTE bS).
Qed.

(* ... and d-separated given {b} when the chain is all of a's and b's neighbourhood. *)
Theorem chain_dsep G a b c :
  acyclic G -> edge G a b -> edge G b c ->
  (forall v, adjacent G a v = (v == b)) ->
  (forall v, adjacent G b v = (v == a) || (v == c)) ->
  dsep G [set a] [set c] [set b].
Proof.
move=> A ab bc adj_a adj_b x y /set1P -> /set1P -> p.
move/(path_via_b A adj_a adj_b p) => [q ip].
apply: (blocks_noncollider ip); last exact: set11.
by rewrite ab bc.
Qed.

(* The fork a ← b → c: d-connected given any S without b, ... *)
Theorem fork_dconnected G S a b c :
  uniq [:: a; b; c] -> edge G b a -> edge G b c -> b \notin S ->
  dconnected G [set a] [set c] S.
Proof.
move=> U ba bc bS /(_ a c (set11 a) (set11 c) _ (simple_path2 false true U ba bc)).
by rewrite blocks_pair (negbTE bS).
Qed.

(* ... and d-separated given {b}. *)
Theorem fork_dsep G a b c :
  acyclic G -> edge G b a -> edge G b c ->
  (forall v, adjacent G a v = (v == b)) ->
  (forall v, adjacent G b v = (v == a) || (v == c)) ->
  dsep G [set a] [set c] [set b].
Proof.
move=> A ba bc adj_a adj_b x y /set1P -> /set1P -> p.
move/(path_via_b A adj_a adj_b p) => [q ip].
apply: (blocks_noncollider ip); last exact: set11.
by rewrite (negbTE (acyclic_asym A ba)) bc.
Qed.

(* The collider a → b ← c: d-separated given the empty set, ... *)
Theorem collider_dsep G a b c :
  acyclic G -> edge G a b -> edge G c b ->
  (forall v, adjacent G a v = (v == b)) ->
  (forall v, adjacent G b v = (v == a) || (v == c)) ->
  dsep G [set a] [set c] set0.
Proof.
move=> A ab cb adj_a adj_b x y /set1P -> /set1P -> p.
move/(path_via_b A adj_a adj_b p) => [q ip].
apply: (blocks_collider ip).
- by rewrite ab (negbTE (acyclic_asym A cb)).
- by rewrite in_set0.
- by rewrite setI0 eqxx.
Qed.

(* ... and d-connected given any S that holds a descendant of b, ... *)
Theorem collider_dconnected G S a b c z :
  uniq [:: a; b; c] -> edge G a b -> edge G c b -> z \in S -> ancestor G b z ->
  dconnected G [set a] [set c] S.
Proof.
move=> U ab cb zS bz /(_ a c (set11 a) (set11 c) _ (simple_path2 true false U ab cb)).
have D : (de G b :&: S == set0) = false.
  by apply/negbTE/set0Pn; exists z; rewrite in_setI in_de bz zS.
by rewrite blocks_pair D andbF.
Qed.

(* ... in particular given {b} ... *)
Corollary collider_dconnected_given_b G a b c :
  uniq [:: a; b; c] -> edge G a b -> edge G c b -> dconnected G [set a] [set c] [set b].
Proof.
move=> U ab cb; apply: (collider_dconnected G [set b] a b c b U ab cb (set11 b)).
exact: connect0.
Qed.

(* ... and given {d} for a child d of b. *)
Corollary collider_dconnected_given_child G a b c d :
  uniq [:: a; b; c] -> edge G a b -> edge G c b -> edge G b d ->
  dconnected G [set a] [set c] [set d].
Proof.
move=> U ab cb bd; apply: (collider_dconnected G [set d] a b c d U ab cb (set11 d)).
exact: connect1.
Qed.

End Paths.
