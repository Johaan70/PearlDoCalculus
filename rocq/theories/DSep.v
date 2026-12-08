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

(* Pairwise disjointness of the three sets of a d-separation statement. The definitions
   do not state it (Pearl09 Def. 1, p. 106; SP08 Def. 4, p. 1945; SP06 Def. 1, p. 3; RERS
   Suppl. pp. 2-3); the statements that use the set form do: RERS p. 344, Proposition 1,
   "For disjoint subsets A, B, C ⊆ V (where C may be empty), A is d-separated from B
   given C in G if and only if [...]"; RERS p. 351, Def. 13, "for arbitrary disjoint sets
   A, B, C"; SP06 Def. 2, p. 3, "Y, X, Z are disjoint" (reading 8; the owner's decision
   after V4). *)
Definition disjoint3 X Y S : bool :=
  [&& [disjoint X & Y], [disjoint X & S] & [disjoint Y & S]].

(* S blocks every path between a vertex of X and a vertex of Y: Pearl09 Def. 1, p. 106,
   "If S blocks all paths from X to Y"; SP08 Def. 4, p. 1945, "all paths from X to Y in
   G are d-separated by Z"; RERS Suppl. p. 3: "Sets A and B are said to be m-separated
   given C, if for all a, b, with a ∈ A and b ∈ B, a and b are m-separated given C"
   (reading 8). *)
Definition blocks_all G X Y S : Prop :=
  forall x y, x \in X -> y \in Y -> dsep_vertices G x y S.

(* The set form, SP08 Def. 4, p. 1945: "Two sets X, Y are said to be d-separated given
   Z in G if all paths from X to Y in G are d-separated by Z", for pairwise disjoint X,
   Y, Z (reading 8). *)
Definition dsep G X Y S : Prop := disjoint3 X Y S /\ blocks_all G X Y S.

(* SP08 Def. 4, p. 1945: "Paths or sets which are not d-separated are said to be
   d-connected." Like d-separation, d-connection is a relation of pairwise disjoint sets
   (reading 78): sets that overlap are neither d-separated nor d-connected
   ([overlap_neither]); for disjoint sets, d-connection is the negation of d-separation
   ([dconnected_dsep]). *)
Definition dconnected G X Y S : Prop := disjoint3 X Y S /\ ~ blocks_all G X Y S.

Lemma dconnected_dsep G X Y S :
  disjoint3 X Y S -> dconnected G X Y S <-> ~ dsep G X Y S.
Proof.
move=> D; split => [[_ N] [_ H] | N]; first exact: N H.
by split => // H; apply: N; split.
Qed.

Lemma overlap_neither G X Y S :
  ~~ disjoint3 X Y S -> ~ dsep G X Y S /\ ~ dconnected G X Y S.
Proof. by move=> /negP N; split => -[D _]; exact: N D. Qed.

(* Three distinct vertices a, b, c. *)
Lemma uniq3 {T : eqType} {a b c : T} :
  uniq [:: a; b; c] -> [/\ a != b, a != c & b != c].
Proof.
move=> U.
have /andP[U1 U2] : (a \notin [:: b; c]) && uniq [:: b; c] := U.
have /andP[U3 _] : (b \notin [:: c]) && uniq [:: c] := U2.
move: U1 U3; rewrite !inE negb_or => /andP[ab ac] bc.
by split.
Qed.

(* Two singletons {a}, {c} and a set S are pairwise disjoint. *)
Lemma disjoint3_set1 (a c : 'I_n) S :
  a != c -> a \notin S -> c \notin S -> disjoint3 [set a] [set c] S.
Proof. by move=> ac aS cS; rewrite /disjoint3 !disjoints1 !inE ac aS cS. Qed.

Lemma disjoint3_set11 (a b c : 'I_n) :
  uniq [:: a; b; c] -> disjoint3 [set a] [set c] [set b].
Proof.
case/uniq3 => ab ac bc.
by apply: disjoint3_set1; rewrite // inE // eq_sym.
Qed.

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
  acyclic G -> disjoint3 X Y S -> adjacent G a b -> a \in X -> b \in Y ->
  dconnected G X Y S.
Proof.
move=> A D ab aX bY; split => // H; have U := uniq2 (adjacent_neq A ab).
case/orP: ab => e.
  by have := H a b aX bY _ (simple_path1 true U e).
by have := H a b aX bY _ (simple_path1 false U e).
Qed.

(* The chain a → b → c: d-connected given any S without a, b, c, ... *)
Theorem chain_dconnected G S a b c :
  uniq [:: a; b; c] -> a \notin S -> c \notin S -> edge G a b -> edge G b c ->
  b \notin S -> dconnected G [set a] [set c] S.
Proof.
move=> U aS cS ab bc bS; have [_ ac _] := uniq3 U.
split; first exact: disjoint3_set1 ac aS cS.
move=> /(_ a c (set11 a) (set11 c) _ (simple_path2 true true U ab bc)).
by rewrite blocks_pair (negbTE bS).
Qed.

(* ... and d-separated given {b} when the chain is all of a's and b's neighbourhood. *)
Theorem chain_dsep G a b c :
  uniq [:: a; b; c] -> acyclic G -> edge G a b -> edge G b c ->
  (forall v, adjacent G a v = (v == b)) ->
  (forall v, adjacent G b v = (v == a) || (v == c)) ->
  dsep G [set a] [set c] [set b].
Proof.
move=> U A ab bc adj_a adj_b; split; first exact: disjoint3_set11 U.
move=> x y /set1P -> /set1P -> p.
move/(path_via_b A adj_a adj_b p) => [q ip].
apply: (blocks_noncollider ip); last exact: set11.
by rewrite ab bc.
Qed.

(* The fork a ← b → c: d-connected given any S without a, b, c, ... *)
Theorem fork_dconnected G S a b c :
  uniq [:: a; b; c] -> a \notin S -> c \notin S -> edge G b a -> edge G b c ->
  b \notin S -> dconnected G [set a] [set c] S.
Proof.
move=> U aS cS ba bc bS; have [_ ac _] := uniq3 U.
split; first exact: disjoint3_set1 ac aS cS.
move=> /(_ a c (set11 a) (set11 c) _ (simple_path2 false true U ba bc)).
by rewrite blocks_pair (negbTE bS).
Qed.

(* ... and d-separated given {b}. *)
Theorem fork_dsep G a b c :
  uniq [:: a; b; c] -> acyclic G -> edge G b a -> edge G b c ->
  (forall v, adjacent G a v = (v == b)) ->
  (forall v, adjacent G b v = (v == a) || (v == c)) ->
  dsep G [set a] [set c] [set b].
Proof.
move=> U A ba bc adj_a adj_b; split; first exact: disjoint3_set11 U.
move=> x y /set1P -> /set1P -> p.
move/(path_via_b A adj_a adj_b p) => [q ip].
apply: (blocks_noncollider ip); last exact: set11.
by rewrite (negbTE (acyclic_asym A ba)) bc.
Qed.

(* The collider a → b ← c: d-separated given the empty set, ... *)
Theorem collider_dsep G a b c :
  uniq [:: a; b; c] -> acyclic G -> edge G a b -> edge G c b ->
  (forall v, adjacent G a v = (v == b)) ->
  (forall v, adjacent G b v = (v == a) || (v == c)) ->
  dsep G [set a] [set c] set0.
Proof.
move=> U A ab cb adj_a adj_b; have [_ ac _] := uniq3 U.
split; first by apply: disjoint3_set1; rewrite ?in_set0.
move=> x y /set1P -> /set1P -> p.
move/(path_via_b A adj_a adj_b p) => [q ip].
apply: (blocks_collider ip).
- by rewrite ab (negbTE (acyclic_asym A cb)).
- by rewrite in_set0.
- by rewrite setI0 eqxx.
Qed.

(* ... and d-connected given any S without a and c that holds a descendant of b, ... *)
Theorem collider_dconnected G S a b c z :
  uniq [:: a; b; c] -> a \notin S -> c \notin S -> edge G a b -> edge G c b ->
  z \in S -> ancestor G b z -> dconnected G [set a] [set c] S.
Proof.
move=> U aS cS ab cb zS bz; have [_ ac _] := uniq3 U.
split; first exact: disjoint3_set1 ac aS cS.
move=> /(_ a c (set11 a) (set11 c) _ (simple_path2 true false U ab cb)).
have D : (de G b :&: S == set0) = false.
  by apply/negbTE/set0Pn; exists z; rewrite in_setI in_de bz zS.
by rewrite blocks_pair D andbF.
Qed.

(* ... in particular given {b} ... *)
Corollary collider_dconnected_given_b G a b c :
  uniq [:: a; b; c] -> edge G a b -> edge G c b -> dconnected G [set a] [set c] [set b].
Proof.
move=> U ab cb; have [ab' _ bc'] := uniq3 U.
have aS : a \notin [set b] by rewrite inE.
have cS : c \notin [set b] by rewrite inE eq_sym.
apply: (collider_dconnected G [set b] a b c b U aS cS ab cb (set11 b)).
exact: connect0.
Qed.

(* ... and given {d} for a child d of b other than a and c. *)
Corollary collider_dconnected_given_child G a b c d :
  uniq [:: a; b; c] -> a != d -> c != d -> edge G a b -> edge G c b -> edge G b d ->
  dconnected G [set a] [set c] [set d].
Proof.
move=> U ad cd ab cb bd.
have aS : a \notin [set d] by rewrite inE.
have cS : c \notin [set d] by rewrite inE.
apply: (collider_dconnected G [set d] a b c d U aS cS ab cb (set11 d)).
exact: connect1.
Qed.

End Paths.
