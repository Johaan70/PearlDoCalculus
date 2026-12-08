(* Phase V, unit V5, R2: the computable check of DSepCheck.v on the chain, the fork
   and the collider, by vm_compute. The same facts hold for every graph of these
   shapes by the general theorems of DSep.v (chain_dsep, chain_dconnected, ...). *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From mathcomp Require Import fintype finset.
From PearlRocq Require Import Graph DSep DSepCheck.

Unset Printing Implicit Defensive.

(* The graph on 'I_m with the arrows i → j for the pairs (i, j) in es, no latent
   vertex (a test helper). *)
Definition graph_of (m : nat) (es : seq (nat * nat)) : graph m :=
  Graph (fun u v : 'I_m => (nat_of_ord u, nat_of_ord v) \in es) set0.

(* The chain 0 → 1 → 2, the fork 0 ← 1 → 2, the collider 0 → 1 ← 2 (Pearl09 p. 106,
   Def. 1 and its examples), and the collider with a child, 0 → 1 ← 2, 1 → 3. *)
Definition chain3 : graph 3 := graph_of 3 [:: (0, 1); (1, 2)].
Definition fork3 : graph 3 := graph_of 3 [:: (1, 0); (1, 2)].
Definition collider3 : graph 3 := graph_of 3 [:: (0, 1); (2, 1)].
Definition collider4 : graph 4 := graph_of 4 [:: (0, 1); (2, 1); (1, 3)].

Definition t0 : 'I_3 := @Ordinal 3 0 isT.
Definition t1 : 'I_3 := @Ordinal 3 1 isT.
Definition t2 : 'I_3 := @Ordinal 3 2 isT.
Definition f0 : 'I_4 := @Ordinal 4 0 isT.
Definition f1 : 'I_4 := @Ordinal 4 1 isT.
Definition f2 : 'I_4 := @Ordinal 4 2 isT.
Definition f3 : 'I_4 := @Ordinal 4 3 isT.

(* Chain: d-connected given ∅, d-separated given {1}. *)
Lemma chain3_check :
  ~~ dsepb chain3 [:: t0] [:: t2] [::] && dsepb chain3 [:: t0] [:: t2] [:: t1].
Proof. by vm_compute. Qed.

(* Fork: the same. *)
Lemma fork3_check :
  ~~ dsepb fork3 [:: t0] [:: t2] [::] && dsepb fork3 [:: t0] [:: t2] [:: t1].
Proof. by vm_compute. Qed.

(* Collider: d-separated given ∅, d-connected given {1}. *)
Lemma collider3_check :
  dsepb collider3 [:: t0] [:: t2] [::] && ~~ dsepb collider3 [:: t0] [:: t2] [:: t1].
Proof. by vm_compute. Qed.

(* Collider with the child 1 → 3: d-separated given ∅, d-connected given {1} and
   given {3}. *)
Lemma collider4_check :
  [&& dsepb collider4 [:: f0] [:: f2] [::], ~~ dsepb collider4 [:: f0] [:: f2] [:: f1]
    & ~~ dsepb collider4 [:: f0] [:: f2] [:: f3]].
Proof. by vm_compute. Qed.

(* Adjacent vertices: d-connected whatever the conditioning set. *)
Lemma adjacent_check :
  [&& ~~ dsepb chain3 [:: t0] [:: t1] [:: t2], ~~ dsepb chain3 [:: t1] [:: t0] [:: t2]
    & ~~ dsepb collider4 [:: f1] [:: f3] [:: f0; f2]].
Proof. by vm_compute. Qed.

(* Through the reflection lemma, the definition itself on the chain. *)
Lemma chain3_dsep :
  dsep chain3 [set x in [:: t0]] [set x in [:: t2]] [set x in [:: t1]].
Proof. by apply/dsepP; vm_compute. Qed.

Lemma chain3_dconnected :
  dconnected chain3 [set x in [:: t0]] [set x in [:: t2]] [set x in [::]].
Proof. by apply: dconnected_seq; vm_compute. Qed.

(* Sets that overlap are neither d-separated nor d-connected (reading 78): in the
   collider 0 → 1 ← 2, {0} blocks the only path from 0 to 2, but {0} and the
   conditioning set {0} overlap. *)
Lemma overlap_check :
  [&& blocks_allb collider3 [:: t0] [:: t2] [:: t0],
      ~~ dsepb collider3 [:: t0] [:: t2] [:: t0]
    & ~~ disjoint3b [:: t0] [:: t2] [:: t0]].
Proof. by vm_compute. Qed.

Lemma overlap_neither_collider3 :
  ~ dsep collider3 [set x in [:: t0]] [set x in [:: t2]] [set x in [:: t0]] /\
  ~ dconnected collider3 [set x in [:: t0]] [set x in [:: t2]] [set x in [:: t0]].
Proof. by apply: overlap_neither; rewrite disjoint3_seqE; vm_compute. Qed.
