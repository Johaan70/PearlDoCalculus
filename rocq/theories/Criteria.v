(* Phase V, unit V5, R5: back-door and front-door paths, the back-door criterion
   (Pearl09 Def. 3) and the front-door criterion (SP08 p. 1949), with computable checks
   by enumeration of the candidate paths (as in DSepCheck.v) and their reflection lemmas.
   Since V4 both criteria require their three sets to be pairwise disjoint.
   Sources: rocq/SOURCES.md, sections R5.1, R5.2 and R5.5; readings in
   rocq/DEFINITIONS.md (20, 21, 22). *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq path.
From mathcomp Require Import fintype fingraph finset.
From PearlRocq Require Import Graph DSep DSepCheck.

Unset Printing Implicit Defensive.

Section Criteria.
Context {n : nat}.
Implicit Types (G : graph n) (X Y S Z : {set 'I_n}).

(* The edge of a path at its start x points into x (the first step is (false, v), the
   edge x ← v), or away from x (the first step is (true, v), the edge x → v). Paths
   are written as in DSep.v. *)
Definition into_start (p : seq (bool * 'I_n)) : bool :=
  if p is (d, _) :: _ then ~~ d else false.
Definition out_of_start (p : seq (bool * 'I_n)) : bool :=
  if p is (d, _) :: _ then d else false.

(* Back-door and front-door paths. SP08 p. 1947: "A path connecting X and Y which begins
   with an arrow pointing to X is called a back-door path from X, while a path beginning
   with an arrow pointing away from X is called a front-door path from X"; Pearl09
   p. 114: "all paths that end with an arrow pointing to X" (reading 20). Whether the
   path is blocked is a separate condition. *)
Definition backdoor_path G (x y : 'I_n) (p : seq (bool * 'I_n)) : bool :=
  simple_path G x y p && into_start p.
Definition frontdoor_path G (x y : 'I_n) (p : seq (bool * 'I_n)) : bool :=
  simple_path G x y p && out_of_start p.

(* S blocks every back-door path from a vertex of X to a vertex of Y (Pearl09 Def. 3,
   condition 2: "The elements of S “block” all “back-door” paths from X to Y";
   "blocking" as in Def. 1, DSep.v's [blocks]). *)
Definition backdoor_blocked G X Y S : Prop :=
  forall x y p, x \in X -> y \in Y -> backdoor_path G x y p -> blocks G S p.

(* The back-door criterion, Pearl09 Def. 3, p. 114: "A set S is admissible (or
   “sufficient”) for adjustment if two conditions hold: 1. No element of S is a
   descendant of X 2. The elements of S “block” all “back-door” paths from X to Y";
   SP08 pp. 1948-1949, for sets. X, Y and S are pairwise disjoint (DSep.v's [disjoint3]):
   no page of the sources states it for the criterion, it is the owner's decision after
   V4, as for d-separation (reading 21). S is a set of observed vertices (Pearl09 p. 116:
   "no set of observed covariates"); descendants are reflexive (reading 3), so condition
   1 also makes S and X disjoint (reading 21). *)
Definition backdoor_criterion G X Y S : Prop :=
  [/\ disjoint3 X Y S, S \subset observed G, S :&: de_set G X == set0
    & backdoor_blocked G X Y S].

(* Z intercepts every directed path from a vertex of X to a vertex of Y: the path
   x → v_1 → ... → v_k = y has a vertex v_i in Z (SP08 p. 1949: "the downward flow of the
   effect of X on Y can be decomposed into the flow from X to Z, and the flow from Z to
   Y"; reading 22, condition (b)). *)
Definition intercepts G X Y Z : Prop :=
  forall x y (p : seq 'I_n), x \in X -> y \in Y -> directed_path G x y p ->
    has (fun v => v \in Z) p.

(* The front-door criterion, SP08 p. 1949: "Z must d-separate all front-door paths from X
   to Y. [...] there are no back-door paths from X to Z, and all back-door paths from Z
   to Y are blocked by X"; read as in reading 22: X, Y and Z are pairwise disjoint (SP08
   p. 1949: "a set Z located downstream of X but upstream of Y", "no intermediate
   variables between X and Y"; reading 22), Z is a set of observed vertices that
   intercepts every directed path from X to Y, no back-door path from X to Z is
   d-connected given the empty set, and X blocks every back-door path from Z to Y. *)
Definition frontdoor_criterion G X Y Z : Prop :=
  [/\ disjoint3 X Y Z, Z \subset observed G, intercepts G X Y Z,
      backdoor_blocked G X Z set0 & backdoor_blocked G Z Y X].

(* SP08's first condition read literally (reading 22, condition (a)): Z blocks every
   front-door path from a vertex of X to a vertex of Y. *)
Definition frontdoor_blocked G X Y Z : Prop :=
  forall x y p, x \in X -> y \in Y -> frontdoor_path G x y p -> blocks G Z p.

Lemma backdoor_path_simple G x y p : backdoor_path G x y p -> simple_path G x y p.
Proof. by case/andP. Qed.

Lemma frontdoor_path_simple G x y p : frontdoor_path G x y p -> simple_path G x y p.
Proof. by case/andP. Qed.

(* Condition 1 of Def. 3 from the ancestor relation. *)
Lemma de_set_disjoint G X S :
  (forall s x, s \in S -> x \in X -> ~~ ancestor G x s) -> S :&: de_set G X == set0.
Proof.
move=> H; apply/eqP/setP => s; rewrite in_setI in_set0 /de_set inE.
apply/negbTE/negP => /andP [sS /exists_inP [x xX xs]].
by move/negP: (H s x sS xX); apply.
Qed.

(* Finite sets given by short sequences. *)
Lemma set_seq1 (a : 'I_n) : [set x in [:: a]] = [set a].
Proof. by apply/setP => v; rewrite !inE. Qed.

Lemma set_seq0 : [set x in ([::] : seq 'I_n)] = set0.
Proof. by apply/setP => v; rewrite !inE. Qed.

(* ---------------------------------------------------------------------------- *)
(* Computable checks.                                                           *)

(* Every candidate path p from a vertex of xs to a vertex of ys (fewer than n steps)
   with the property P x y p is blocked by ss. *)
Definition paths_blockedb (P : 'I_n -> 'I_n -> seq (bool * 'I_n) -> bool) G
    (xs ys ss : seq 'I_n) : bool :=
  all (fun x => all (fun y => all (fun k =>
    all (fun p => P x y p ==> blocksb G ss p) (seqs (steps n) k))
    (iota 0 n)) ys) xs.

Lemma paths_blockedP (P : 'I_n -> 'I_n -> seq (bool * 'I_n) -> bool) G
    (xs ys ss : seq 'I_n) :
  (forall x y p, P x y p -> simple_path G x y p) ->
  reflect (forall x y p, x \in [set x in xs] -> y \in [set y in ys] -> P x y p ->
             blocks G [set s in ss] p)
          (paths_blockedb P G xs ys ss).
Proof.
move=> PS; apply: (iffP idP) => [H x y p | H].
  rewrite !inE => xX yY Pp; rewrite -blocksb_blocks.
  have pk : p \in seqs (steps n) (size p).
    by apply: seqs_complete => s _; exact: mem_steps.
  have kn : size p \in iota 0 n.
    by rewrite mem_iota add0n leq0n (simple_path_size (PS x y p Pp)).
  by move/allP/(_ x xX)/allP/(_ y yY)/allP/(_ (size p) kn)/allP/(_ p pk)/implyP/(_ Pp): H.
apply/allP => x xX; apply/allP => y yY; apply/allP => k _; apply/allP => p _.
apply/implyP => Pp; rewrite blocksb_blocks.
have xX' : x \in [set x in xs] by rewrite inE.
have yY' : y \in [set y in ys] by rewrite inE.
exact: H x y p xX' yY' Pp.
Qed.

Lemma backdoor_blockedP G (xs ys ss : seq 'I_n) :
  reflect (backdoor_blocked G [set x in xs] [set y in ys] [set s in ss])
          (paths_blockedb (backdoor_path G) G xs ys ss).
Proof. exact: (paths_blockedP (backdoor_path G) G xs ys ss (@backdoor_path_simple G)). Qed.

Lemma frontdoor_blockedP G (xs ys ss : seq 'I_n) :
  reflect (frontdoor_blocked G [set x in xs] [set y in ys] [set s in ss])
          (paths_blockedb (frontdoor_path G) G xs ys ss).
Proof.
exact: (paths_blockedP (frontdoor_path G) G xs ys ss (@frontdoor_path_simple G)).
Qed.

Lemma has_in_seq (zs p : seq 'I_n) :
  has (fun v => v \in [set z in zs]) p = has (fun v => v \in zs) p.
Proof. by apply: eq_has => v /=; rewrite inE. Qed.

(* Every candidate directed path (fewer than n edges) from a vertex of xs to a vertex of
   ys has a vertex in zs. *)
Definition interceptb G (xs ys zs : seq 'I_n) : bool :=
  all (fun x => all (fun y => all (fun k =>
    all (fun p => directed_path G x y p ==> has (fun v => v \in zs) p)
      (seqs (verts n) k))
    (iota 0 n)) ys) xs.

Lemma interceptP G (xs ys zs : seq 'I_n) :
  reflect (intercepts G [set x in xs] [set y in ys] [set z in zs]) (interceptb G xs ys zs).
Proof.
apply: (iffP idP) => [H x y p | H].
  rewrite has_in_seq !inE => xX yY dp.
  have /and4P [_ _ U _] := dp.
  have pk : p \in seqs (verts n) (size p).
    by apply: seqs_complete => v _; exact: mem_verts.
  have kn : size p \in iota 0 n by rewrite mem_iota add0n leq0n (uniq_size_lt U).
  by move/allP/(_ x xX)/allP/(_ y yY)/allP/(_ (size p) kn)/allP/(_ p pk)/implyP/(_ dp): H.
apply/allP => x xX; apply/allP => y yY; apply/allP => k _; apply/allP => p _.
apply/implyP => dp; rewrite -has_in_seq.
have xX' : x \in [set x in xs] by rewrite inE.
have yY' : y \in [set y in ys] by rewrite inE.
exact: H x y p xX' yY' dp.
Qed.

End Criteria.
