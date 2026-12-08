(* Phase V, unit V5, R2: a computable d-separation check, by enumeration of the
   candidate paths, and its reflection lemma [dsepP] against [dsep] (DSep.v); since V4
   the check also tests that the three sets are pairwise disjoint ([disjoint3b]).
   MathComp's enumeration of 'I_n and its finite sets go through [insub], whose
   decision [idP] is opaque, so they do not reduce under [vm_compute]. The check
   therefore lists the vertices itself ([verts]) and takes its sets as sequences;
   [dsepP] relates it to [dsep] on the corresponding finite sets. *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq path.
From mathcomp Require Import fintype fingraph finset.
From PearlRocq Require Import Graph DSep.

Unset Printing Implicit Defensive.

(* The vertices 0, ..., m - 1 of 'I_m, built without [insub]. *)
Fixpoint verts (m : nat) : seq 'I_m :=
  match m return seq 'I_m with
  | 0 => [::]
  | m'.+1 => ord0 :: map (lift ord0) (verts m')
  end.

Lemma mem_verts {m} (v : 'I_m) : v \in verts m.
Proof.
elim: m v => [|m IH] v; first by case: v => m im; exfalso; move: im; rewrite ltn0.
change (v \in @ord0 m :: map (lift (@ord0 m)) (verts m)); rewrite in_cons.
case: (unliftP ord0 v) => [j -> | ->]; last by rewrite eqxx.
by rewrite (map_f (lift (@ord0 m)) (IH j)) orbT.
Qed.

Lemma size_verts m : size (verts m) = m.
Proof. by elim: m => //= m IH; rewrite size_map IH. Qed.

(* A sequence without repetition in 'I_m has at most m elements. *)
Lemma uniq_size_lt {m} {x : 'I_m} {s} : uniq (x :: s) -> size s < m.
Proof.
move=> U; have /= := uniq_leq_size U (fun v _ => mem_verts v).
by rewrite size_verts.
Qed.

(* All sequences of length k over the list A. *)
Section Sequences.
Context {T : eqType}.

Fixpoint seqs (A : seq T) (k : nat) : seq (seq T) :=
  if k is k'.+1 then flatten [seq [seq x :: s | s <- seqs A k'] | x <- A]
  else [:: [::]].

Lemma seqs_complete (A : seq T) p : {subset p <= A} -> p \in seqs A (size p).
Proof.
elim: p => [|x p IH] sub; first by [].
have xA : x \in A by apply: sub; exact: mem_head.
have pA : p \in seqs A (size p).
  by apply: IH => y yp; apply: sub; rewrite in_cons yp orbT.
apply/flattenP; exists [seq x :: s | s <- seqs A (size p)].
  exact: (map_f (fun y => [seq y :: s | s <- seqs A (size p)]) xA).
exact: (map_f (cons x) pA).
Qed.

End Sequences.

(* All steps (d, v) of a path in a graph on 'I_m. *)
Definition steps (m : nat) : seq (bool * 'I_m) :=
  [seq (true, v) | v <- verts m] ++ [seq (false, v) | v <- verts m].

Lemma mem_steps m (s : bool * 'I_m) : s \in steps m.
Proof.
case: s => [[] v]; rewrite mem_cat; apply/orP; [left | right].
  exact: (map_f (fun w : 'I_m => (true, w)) (mem_verts v)).
exact: (map_f (fun w : 'I_m => (false, w)) (mem_verts v)).
Qed.

Section Check.
Context {n : nat}.
Implicit Types (G : graph n) (xs ys ss : seq 'I_n) (p : seq (bool * 'I_n)).

(* A path has fewer than n steps. *)
Lemma simple_path_size {G x y p} : simple_path G x y p -> size p < n.
Proof.
case/and4P=> _ _ U _; rewrite -(size_map snd p); exact: uniq_size_lt U.
Qed.

(* Computable ancestors: v = z, or a directed path of fewer than n steps. *)
Definition ancb G (v z : 'I_n) : bool :=
  (v == z) || has (fun k => has (directed_path G v z) (seqs (verts n) k)) (iota 0 n).

Lemma ancb_ancestor G v z : ancb G v z = ancestor G v z.
Proof.
apply/idP/ancestorP => [/orP[/eqP -> | /hasP[k _ /hasP[p _ dp]]] | [-> | [p dp]]].
- by left.
- by right; exists p.
- by rewrite /ancb eqxx.
- apply/orP; right; apply/hasP; exists (size p).
    case/and4P: (dp) => _ _ U _.
    by rewrite mem_iota add0n leq0n (uniq_size_lt U).
  apply/hasP; exists p => //.
  by apply: seqs_complete => w _; exact: mem_verts.
Qed.

(* Computable blocking, with the conditioning set given as a sequence. *)
Definition blocksb G ss p : bool :=
  has (fun t => ~~ collider t && (node_vertex t \in ss)) (interior p)
  || has (fun t => [&& collider t, node_vertex t \notin ss
                     & ~~ has (ancb G (node_vertex t)) ss]) (interior p).

Lemma de_setI_seq G v ss :
  (de G v :&: [set s in ss] == set0) = ~~ has (ancb G v) ss.
Proof.
apply: negb_inj; rewrite negbK.
apply/set0Pn/hasP => [[z] | [z zs avz]].
  by rewrite in_setI in_de inE -ancb_ancestor => /andP[avz zs]; exists z.
by exists z; rewrite in_setI in_de inE -ancb_ancestor avz zs.
Qed.

Lemma blocksb_blocks G ss p : blocksb G ss p = blocks G [set s in ss] p.
Proof.
rewrite /blocksb /blocks; congr (_ || _); apply: eq_has => t /=.
  by rewrite inE.
by rewrite inE de_setI_seq.
Qed.

(* Disjointness of two sets given as sequences, computed. *)
Definition disjointb xs ys : bool := all (fun x => x \notin ys) xs.

Definition disjoint3b xs ys ss : bool :=
  [&& disjointb xs ys, disjointb xs ss & disjointb ys ss].

Lemma disjoint_seqE xs ys : [disjoint [set x in xs] & [set y in ys]] = disjointb xs ys.
Proof.
rewrite /disjointb; apply/idP/allP => [D x xX | H].
  have xX' : x \in [set x in xs] by rewrite inE.
  by move: (disjointFr D xX'); rewrite inE /= => ->.
rewrite disjoints_subset; apply/subsetP => v; rewrite in_setC !inE => vX.
exact: H v vX.
Qed.

Lemma disjoint3_seqE xs ys ss :
  disjoint3 [set x in xs] [set y in ys] [set s in ss] = disjoint3b xs ys ss.
Proof. by rewrite /disjoint3 /disjoint3b !disjoint_seqE. Qed.

(* Every candidate path from xs to ys that is a path is blocked by ss. *)
Definition blocks_allb G xs ys ss : bool :=
  all (fun x => all (fun y => all (fun k =>
    all (fun p => simple_path G x y p ==> blocksb G ss p) (seqs (steps n) k))
    (iota 0 n)) ys) xs.

Lemma blocks_allP G xs ys ss :
  reflect (blocks_all G [set x in xs] [set y in ys] [set s in ss]) (blocks_allb G xs ys ss).
Proof.
apply: (iffP idP) => [H x y | H].
  rewrite !inE => xX yY p sp; rewrite -blocksb_blocks.
  have pk : p \in seqs (steps n) (size p) by apply: seqs_complete => s _; exact: mem_steps.
  have kn : size p \in iota 0 n by rewrite mem_iota add0n leq0n (simple_path_size sp).
  by move/allP/(_ x xX)/allP/(_ y yY)/allP/(_ (size p) kn)/allP/(_ p pk)/implyP/(_ sp): H.
apply/allP => x xX; apply/allP => y yY; apply/allP => k _; apply/allP => p _.
apply/implyP => sp; rewrite blocksb_blocks.
have xX' : x \in [set x in xs] by rewrite inE.
have yY' : y \in [set y in ys] by rewrite inE.
exact: H x y xX' yY' p sp.
Qed.

(* The check: xs, ys, ss are pairwise disjoint, and every candidate path from xs to ys
   is blocked by ss. *)
Definition dsepb G xs ys ss : bool := disjoint3b xs ys ss && blocks_allb G xs ys ss.

(* The reflection lemma: the check decides d-separation, for every graph. *)
Theorem dsepP G xs ys ss :
  reflect (dsep G [set x in xs] [set y in ys] [set s in ss]) (dsepb G xs ys ss).
Proof.
rewrite /dsepb -disjoint3_seqE; exact: (andPP idP (blocks_allP G xs ys ss)).
Qed.

(* d-connection, from the check: disjoint sets that the check does not separate. *)
Lemma dconnected_seq G xs ys ss :
  disjoint3b xs ys ss -> ~~ dsepb G xs ys ss ->
  dconnected G [set x in xs] [set y in ys] [set s in ss].
Proof.
rewrite -disjoint3_seqE => D /dsepP N.
by split => // H; apply: N; split.
Qed.

End Check.
