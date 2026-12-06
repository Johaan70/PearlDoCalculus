(* Phase V, unit V5, R6: mixed graphs on vertices that are natural numbers, for the ID
   check: induced subgraphs, ancestors, districts (c-components), C(G), and the latent
   projection of a graph whose latent vertices have no parents. Everything here is
   computable (by vm_compute) and stated with reflection lemmas against the papers'
   definitions. Sources: rocq/SOURCES.md, sections R2.3, R2.4, R3.9, R6.1, R6.2;
   readings in rocq/DEFINITIONS.md (readings 3, 24, 25, 53, 54, 56). *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq path.

Unset Printing Implicit Defensive.

(* Comparisons of counts (helpers): if p implies q, fewer elements of s satisfy p
   than q, strictly so if some x of s satisfies q but not p. *)
Lemma count_le {p q : pred nat} {s} : (forall y, p y -> q y) -> count p s <= count q s.
Proof.
move=> pq; elim: s => //= y s IH; case py: (p y).
  by rewrite (pq y py) leq_add2l.
by rewrite add0n (leq_trans IH) // leq_addl.
Qed.

Lemma count_lt {p q : pred nat} {s x} :
  (forall y, p y -> q y) -> x \in s -> q x -> ~~ p x -> count p s < count q s.
Proof.
move=> pq; elim: s => [|y s IH]; first by rewrite in_nil.
rewrite in_cons => /orP[/eqP <- qx px | xs qx px] /=.
  by rewrite (negbTE px) qx add0n add1n ltnS (count_le pq).
have IHs := IH xs qx px.
case py: (p y); first by rewrite (pq y py) !add1n ltnS.
by rewrite add0n (leq_trans IHs) // leq_addl.
Qed.

Lemma count_lt_size {p : pred nat} {s x} : x \in s -> ~~ p x -> count p s < size s.
Proof.
move=> xs px; rewrite -count_predT.
exact: (count_lt (q := predT) (fun _ _ => isT) xs isT px).
Qed.

(* Lists as sets of vertices: V \ X (SP08 p. 1947, "G \ X"; Fig. 4, lines 3, 4). *)
Definition diff (V X : seq nat) : seq nat := [seq v <- V | v \notin X].

Lemma mem_diff V X v : (v \in diff V X) = (v \notin X) && (v \in V).
Proof. exact: mem_filter. Qed.

Section Closure.
Variables (V : seq nat) (r : rel nat).
Implicit Types (S T p : seq nat) (a b c u v : nat).

(* The edges of r between vertices of V: the induced subgraph G_V (SP08 p. 1947: "the
   subgraph of G containing all vertices in X, and edges between these vertices"; RERS
   Suppl. p. 2: "the induced subgraph G_T of G contains the vertex set T, and the subset
   of edges in E that have both endpoints in T"). *)
Definition rin : rel nat := fun a b => [&& a \in V, b \in V & r a b].

(* a = b, or a path a - ... - b along r in G_V with distinct vertices (SP08 p. 1945: "By
   a path we mean a sequence of distinct nodes where each node is connected to the next in
   the sequence by an edge"; RERS Suppl. pp. 1-2: "A vertex a is said to be an ancestor of
   a vertex d if either there is a directed path a →···→ d from a to d, or a = d"). With r
   the directed edges this is RERS's ancestor relation, with r the bidirected arcs RERS's
   district relation (below). *)
Definition reach (a b : nat) : Prop :=
  a \in V /\ exists p, [/\ path rin a p, uniq (a :: p) & last a p = b].

(* The same without distinct vertices (a helper). *)
Definition walk (a b : nat) : Prop := a \in V /\ exists p, path rin a p /\ last a p = b.

(* One step of the computation of the vertices of V that reach S: add every vertex with
   an edge into the current set. [closure S] iterates it |V| times. *)
Definition cl_step (T : seq nat) : seq nat := [seq a <- V | (a \in T) || has (rin a) T].

Definition closure (S : seq nat) : seq nat :=
  iter (size V) cl_step [seq a <- V | a \in S].

(* The maximal classes of a symmetric r: the closures of the single vertices of V, each
   listed once (RERS Def. 3, p. 346; SP06 p. 3: "uniquely partitioned into a set C(G)
   of maximal C-components"). *)
Definition ccomps : seq (seq nat) := undup [seq closure [:: v] | v <- V].

Lemma mem_cl_step T a : (a \in cl_step T) = ((a \in T) || has (rin a) T) && (a \in V).
Proof. exact: mem_filter. Qed.

Lemma filter_self (p : pred nat) : [seq a <- V | a \in filter p V] = filter p V.
Proof. by apply: eq_in_filter => a aV; rewrite mem_filter aV andbT. Qed.

Lemma iter_filter S k :
  iter k cl_step [seq a <- V | a \in S]
  = [seq a <- V | a \in iter k cl_step [seq a <- V | a \in S]].
Proof.
case: k => [|k]; first by rewrite /= filter_self.
by rewrite iterS /cl_step filter_self.
Qed.

Lemma iter_in {S k a} : a \in iter k cl_step [seq b <- V | b \in S] -> a \in V.
Proof. by rewrite iter_filter mem_filter => /andP[]. Qed.

Lemma iter_walk S k a :
  a \in iter k cl_step [seq b <- V | b \in S] -> exists2 b, b \in S & walk a b.
Proof.
elim: k a => [|k IH] a.
  rewrite /= mem_filter => /andP[aS aV].
  by exists a => //; split=> //; exists [::].
rewrite iterS mem_cl_step => /andP[aT aV].
case/orP: aT => [/IH // | /hasP[c cT ac]].
have [b bS [cV [p [P L]]]] := IH c cT.
exists b => //; split=> //; exists (c :: p); split; first by apply/andP.
exact: L.
Qed.

Lemma walk_iter {S p a} :
  a \in V -> path rin a p -> last a p \in S ->
  a \in iter (size p) cl_step [seq b <- V | b \in S].
Proof.
elim: p a => [|c p IH] a aV.
  by rewrite /= => _ aS; rewrite mem_filter aS aV.
case/andP=> ac P L.
have cV : c \in V by case/and3P: ac.
have -> : size (c :: p) = (size p).+1 by [].
rewrite iterS mem_cl_step aV andbT; apply/orP; right; apply/hasP; exists c => //.
exact: IH c cV P L.
Qed.

Lemma iter_sub S k :
  {subset iter k cl_step [seq b <- V | b \in S] <= iter k.+1 cl_step [seq b <- V | b \in S]}.
Proof. by move=> a aI; rewrite iterS mem_cl_step aI (iter_in aI). Qed.

Lemma iter_leq S k m : k <= m ->
  {subset iter k cl_step [seq b <- V | b \in S] <= iter m cl_step [seq b <- V | b \in S]}.
Proof.
move=> km a; rewrite -(subnK km); elim: (m - k) => [|d IH] // aI.
by rewrite addSn; exact: (iter_sub _ _ _ (IH aI)).
Qed.

Lemma path_in {a p} : path rin a p -> all (fun c => c \in V) p.
Proof. by elim: p a => [|c p IH] a //= /andP[/and3P[_ -> _] /IH]. Qed.

Lemma walk_reach a b : walk a b <-> reach a b.
Proof.
split=> [[aV [p [P <-]]] | [aV [p [P _ L]]]]; last by split=> //; exists p.
by split=> //; case/shortenP: P => q Q U _; exists q.
Qed.

(* The reflection lemma: [closure S] is the set of vertices of V that reach S. *)
Theorem closureP S a : reflect (exists2 b, b \in S & reach a b) (a \in closure S).
Proof.
rewrite /closure; apply: (iffP idP) => [/iter_walk [b bS /walk_reach R] | ].
  by exists b.
case=> b bS [aV [p [P U L]]].
have sub : {subset a :: p <= V}.
  move=> c; rewrite in_cons => /orP[/eqP -> // | cp].
  exact: (allP (path_in P)) c cp.
have pV : size p < size V by have := uniq_leq_size U sub.
have Lp : last a p \in S by rewrite L.
exact: (iter_leq S _ _ (ltnW pV) a (walk_iter aV P Lp)).
Qed.

Lemma closure_walk S a : a \in closure S <-> exists2 b, b \in S & walk a b.
Proof.
split=> [/closureP [b bS /walk_reach W] | [b bS /walk_reach R]]; first by exists b.
by apply/closureP; exists b.
Qed.

Lemma closure_filter S : closure S = [seq a <- V | a \in closure S].
Proof. exact: iter_filter. Qed.

Lemma closure_in {S a} : a \in closure S -> a \in V.
Proof. exact: iter_in. Qed.

Lemma closure_size S : has (fun v => v \notin closure S) V -> size (closure S) < size V.
Proof.
case/hasP=> v vV vS; rewrite closure_filter size_filter.
by apply: (count_lt_size vV).
Qed.

Lemma walk_trans {a b c} : walk a b -> walk b c -> walk a c.
Proof.
move=> [aV [p [P <-]]] [_ [q [Q <-]]].
split=> //; exists (p ++ q); split; first by rewrite cat_path P Q.
by rewrite last_cat.
Qed.

Lemma rin_sym : symmetric r -> symmetric rin.
Proof. by move=> rs a b; rewrite /rin rs; case: (a \in V); case: (b \in V). Qed.

Lemma walk_sym {a b} : symmetric r -> walk a b -> walk b a.
Proof.
move=> rs [aV [p [P <-]]].
have bV : last a p \in V.
  have := mem_last a p; rewrite in_cons => /orP[/eqP -> // | lp].
  exact: (allP (path_in P)) _ lp.
split=> //; exists (rev (belast a p)); split.
  have E : (fun z => rin^~ z) =2 rin by move=> z y; exact: rin_sym rs y z.
  by rewrite rev_path (eq_path E).
case: p {P bV} => [|c p] //.
by rewrite [belast _ _]/= rev_cons last_rcons.
Qed.

Lemma mem_closure1 a v : a \in closure [:: v] <-> walk a v.
Proof.
split=> [/closure_walk [b] | W]; first by rewrite mem_seq1 => /eqP ->.
by apply/closure_walk; exists v => //; exact: mem_head.
Qed.

(* For a symmetric r the classes partition V: a vertex of the class of v has the same
   class. *)
Lemma closure1_eq {u v} : symmetric r -> u \in closure [:: v] ->
  closure [:: u] = closure [:: v].
Proof.
move=> rs /mem_closure1 uv.
rewrite (closure_filter [:: u]) (closure_filter [:: v]).
apply: eq_in_filter => a _; apply/idP/idP => /mem_closure1 W; apply/mem_closure1.
  exact: walk_trans W uv.
exact: walk_trans W (walk_sym rs uv).
Qed.

Lemma ccomps_in {S} : S \in ccomps -> {subset S <= V}.
Proof. by rewrite /ccomps mem_undup => /mapP[s _ ->] a; exact: closure_in. Qed.

Lemma ccomps_size : size ccomps <= size V.
Proof. by rewrite /ccomps (leq_trans (size_undup _)) // size_map leqnn. Qed.

(* With two classes or more, no class is all of V. *)
Lemma ccomps_proper {S} : symmetric r -> S \in ccomps -> 1 < size ccomps ->
  exists2 v, v \in V & v \notin S.
Proof.
move=> rs; rewrite /ccomps mem_undup => /mapP[s _ ->] C2.
have [Hall | /allPn [v vV vS]] := boolP (all (fun v => v \in closure [:: s]) V).
  exfalso; move: C2; apply/negP; rewrite -leqNgt.
  have sub : {subset undup [seq closure [:: v] | v <- V] <= [:: closure [:: s]]}.
    move=> T; rewrite mem_undup => /mapP[t tV ->]; rewrite mem_seq1.
    by rewrite (closure1_eq rs (allP Hall t tV)) eqxx.
  by have := uniq_leq_size (undup_uniq _) sub.
by exists v.
Qed.

Lemma ccomps_lt {S} : symmetric r -> S \in ccomps -> 1 < size ccomps ->
  size S < size V.
Proof.
move=> rs SC C2; have [v vV vS] := ccomps_proper rs SC C2.
move: SC vS; rewrite /ccomps mem_undup => /mapP[s _ ->] vS.
by apply: closure_size; apply/hasP; exists v.
Qed.

End Closure.

(* A directed mixed graph: directed edges and bidirected arcs on vertices that are
   natural numbers (RERS Suppl. p. 1: "A directed mixed graph G(V) is a graph with a set
   of vertices V, and a set of edges E which are each either directed (→) or bidirected
   (↔)"). [dir G a b] is a → b, [bi G a b] is a ↔ b. The vertex set is given apart: the
   pair (G, V) stands for the induced subgraph G_V (SP08 p. 1947), so that G_{An(Y)},
   G_{S'} and G \ X of SP08 Fig. 4 only change V (reading 53). *)
Record mgraph := MGraph { dir : rel nat; bi : rel nat }.

Section Mixed.
Implicit Types (G : mgraph) (V X Y S : seq nat).

(* An(Y)_{G_V}, reflexive (SP08 p. 1947: "An(.)_G"; RERS Suppl. pp. 1-2, p. 344: "every
   vertex is its own ancestor"; reading 3). *)
Definition An G V Y : seq nat := closure V (dir G) Y.

Lemma AnP G V Y a :
  reflect (exists2 y, y \in Y & reach V (dir G) a y) (a \in An G V Y).
Proof. exact: closureP. Qed.

Lemma An_size {G V Y} : has (fun v => v \notin An G V Y) V -> size (An G V Y) < size V.
Proof. exact: closure_size. Qed.

(* G_{X̄}: the arrows into X removed (SP08 p. 1947: "G_{X̄,Y̲} stands for a directed
   graph obtained from G by removing all incoming arrows to X"). The arcs at X are
   removed too (reading 24); ID uses G_{X̄} only through An(Y)_{G_{X̄}}. *)
Definition bar G X : mgraph :=
  MGraph (fun a b => dir G a b && (b \notin X))
         (fun a b => [&& bi G a b, a \notin X & b \notin X]).

(* Siblings: a ↔ b in either order (RERS Suppl. p. 2: "If a ↔ b we say that a is a
   sibling of b (and vice versa)"). *)
Definition sib G : rel nat := fun a b => bi G a b || bi G b a.

Lemma sib_sym G : symmetric (sib G).
Proof. by move=> a b; rewrite /sib orbC. Qed.

(* The district of v in G_V (RERS Suppl. p. 2: "The district of a is the set of vertices
   that are connected to a by a bidirected path (including a itself)"; RERS p. 346:
   "Tian and Pearl (2002) refer to districts in ADMGs as “c-components”"; SP08 Defs. 8-9,
   p. 1947; reading 25). *)
Definition district G V v : seq nat := closure V (sib G) [:: v].

Lemma districtP G V v a : reflect (reach V (sib G) a v) (a \in district G V v).
Proof.
apply: (iffP (closureP _ _ _ _)) => [[b] | R]; first by rewrite mem_seq1 => /eqP ->.
by exists v => //; exact: mem_head.
Qed.

Lemma district_eq G V u v : u \in district G V v -> district G V u = district G V v.
Proof. by move=> H; exact: (closure1_eq _ _ (sib_sym G) H). Qed.

(* C(G_V), the maximal c-components (SP08 p. 1948: "We will denote the set of maximal
   c-components of a given graph G by C(G)"; SP06 p. 3; reading 25). Each is listed as
   the subsequence of V of its vertices, so two of them are equal as sets exactly when
   they are equal as lists. *)
Definition C G V : seq (seq nat) := ccomps V (sib G).

Lemma CP G V S : reflect (exists2 v, v \in V & S = district G V v) (S \in C G V).
Proof. by rewrite /C /ccomps mem_undup; exact: mapP. Qed.

Lemma C_in {G V S} : S \in C G V -> {subset S <= V}.
Proof. exact: ccomps_in. Qed.

Lemma C_size G V : size (C G V) <= size V.
Proof. exact: ccomps_size. Qed.

Lemma C_proper {G V S} :
  S \in C G V -> 1 < size (C G V) -> exists2 v, v \in V & v \notin S.
Proof. exact: (ccomps_proper _ _ (sib_sym G)). Qed.

Lemma C_lt {G V S} : S \in C G V -> 1 < size (C G V) -> size S < size V.
Proof. exact: (ccomps_lt _ _ (sib_sym G)). Qed.

End Mixed.

(* The mixed graph of a graph (n, edges, latent) whose latent vertices have no parents
   (rocq/CORPUS.md, section 2): a → b for each edge between observed vertices, and a ↔ b
   for distinct observed a, b with a common latent parent. This is the latent projection
   of RERS Def. A.2 (Suppl. p. 3): with parentless latent vertices, a directed path whose
   inner vertices are latent is a single edge, and a path whose inner vertices are latent
   non-colliders with arrowheads at both ends is a ← l → b (reading 54). *)
Definition projection (es : seq (nat * nat)) (L : seq nat) : mgraph :=
  MGraph (fun a b => [&& a \notin L, b \notin L & (a, b) \in es])
         (fun a b => [&& a != b, a \notin L, b \notin L
                       & has (fun l => ((l, a) \in es) && ((l, b) \in es)) L]).

(* The observed vertices of a graph on 0, ..., n - 1 (RERS p. 344: "vertex set V ∪̇ L"). *)
Definition observed_of (n : nat) (L : seq nat) : seq nat := [seq v <- iota 0 n | v \notin L].
