(* Phase V, unit V5, R8: the field operations of FormulaSem.v in a MathComp number field
   R ([Rops]), the binary naturals in R ([toR]), and the laws of the latent vertices: a
   law that passes [law_ok] sums to 1 in R ([law_sum1]), and each of its rationals is its
   weight over the common denominator ([ratR_wt]). *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
From mathcomp Require Import fintype bigop ssralg ssrnum.
From Stdlib Require Import BinNat Nnat Pnat.
From PearlRocq Require Import CorpusFormat FormulaSem.

Unset Printing Implicit Defensive.

Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(* A binary natural number in R. *)
Definition toR {R : numFieldType} (k : N) : R := (N.to_nat k)%:R.

(* A number field as a record of field operations (FormulaSem.v): q / 0 = 0 in MathComp,
   as in CORPUS.md 5.3. *)
Definition Rops (R : numFieldType) : fops R :=
  FOps 0 1 +%R *%R (fun a b => a / b) (fun a => a == 0) (fun a b => a == b)
    (fun a b => toR a / toR b).

(* A corpus rational in R (CORPUS.md, section 1). *)
Definition ratR {R : numFieldType} (q : rational) : R := (q.1)%:R / (q.2)%:R.

Section ToR.
Variable R : numFieldType.

Lemma toR_add (a b : N) : toR (N.add a b) = toR a + toR b :> R.
Proof. by rewrite /toR N2Nat.inj_add plusE natrD. Qed.

Lemma toR_mul (a b : N) : toR (N.mul a b) = toR a * toR b :> R.
Proof. by rewrite /toR N2Nat.inj_mul multE natrM. Qed.

Lemma toR0 : toR N0 = 0 :> R.
Proof. by rewrite /toR; exact: mulr0n. Qed.

Lemma toR1 : toR N1 = 1 :> R.
Proof. by rewrite /toR; exact: mulr1n. Qed.

Lemma toR_nat (k : nat) : toR (N.of_nat k) = k%:R :> R.
Proof. by rewrite /toR Nat2N.id. Qed.

Lemma toR_sum (l : seq N) : toR (sumN l) = \sum_(k <- l) toR k :> R.
Proof.
elim: l => [|a l IH]; first by rewrite big_nil; exact: toR0.
by rewrite big_cons -IH -toR_add.
Qed.

Lemma toR_prod (l : seq N) : toR (prodN l) = \prod_(k <- l) toR k :> R.
Proof.
elim: l => [|a l IH]; first by rewrite big_nil; exact: toR1.
by rewrite big_cons -IH -toR_mul.
Qed.

Lemma N_to_nat0 (k : N) : (N.to_nat k == 0)%nat = N.eqb k N0.
Proof.
case: k => [|p] //=.
by case: (Pos2Nat.is_succ p) => m ->.
Qed.

Lemma toR_eq0 (k : N) : (toR k == 0 :> R) = N.eqb k N0.
Proof. by rewrite /toR pnatr_eq0 N_to_nat0. Qed.

Lemma toR_gt0 (k : N) : (0 < toR k :> R) = N.ltb N0 k.
Proof.
rewrite /toR ltr0n lt0n N_to_nat0.
by case: k.
Qed.

Lemma fsumR (l : seq R) : fsum (Rops R) l = \sum_(x <- l) x.
Proof. by elim: l => [|a l IH]; rewrite ?big_nil ?big_cons // -IH. Qed.

Lemma fprodR (l : seq R) : fprod (Rops R) l = \prod_(x <- l) x.
Proof. by elim: l => [|a l IH]; rewrite ?big_nil ?big_cons // -IH. Qed.

Lemma fratR (a b : N) : frat (Rops R) a b = toR a / toR b. Proof. by []. Qed.
Lemma fdivR (a b : R) : fdiv (Rops R) a b = a / b. Proof. by []. Qed.
Lemma fis0R (a : R) : fis0 (Rops R) a = (a == 0). Proof. by []. Qed.

Lemma lawvalR (q : rational) : lawval (Rops R) q = ratR q.
Proof. by rewrite /lawval fratR !toR_nat. Qed.

(* ---------------------------------------------------------------------------- *)
(* Laws.                                                                        *)

Lemma of_nat_neq0 (k : nat) : (0 < k)%nat -> N.of_nat k <> N0.
Proof. by move=> k0 E; move: k0; rewrite -(Nat2N.id k) E. Qed.

Lemma law_den_div (law : seq rational) (q : rational) :
  q \in law -> N.divide (N.of_nat q.2) (law_den law).
Proof.
elim: law => [|q' law IH]; first by rewrite in_nil.
rewrite in_cons => /orP [/eqP -> | qin].
  exact: N.divide_lcm_l.
exact: N.divide_trans (IH qin) (N.divide_lcm_r _ _).
Qed.

Lemma law_den_cons (q : rational) (law : seq rational) :
  law_den (q :: law) = N.lcm (N.of_nat q.2) (law_den law).
Proof. by []. Qed.

Lemma law_den_neq0 (law : seq rational) :
  all (fun q => (0 < q.2)%nat) law -> law_den law <> N0.
Proof.
elim: law => [|q law IH]; first by [].
rewrite law_den_cons => /andP [q0 /IH H] /N.lcm_eq_0 [] //.
exact: of_nat_neq0.
Qed.

Lemma toR_neq0 (k : N) : k <> N0 -> toR k != 0 :> R.
Proof. by move=> k0; rewrite toR_eq0; apply/negP => /N.eqb_eq. Qed.

(* Each rational of a law is its weight over the common denominator. *)
Theorem ratR_wt (law : seq rational) (q : rational) :
  all (fun q => (0 < q.2)%nat) law -> q \in law ->
  ratR q = toR (law_wt (law_den law) q) / toR (law_den law) :> R.
Proof.
move=> pos qin.
have q0 : (0 < q.2)%nat := allP pos q qin.
have D0 := law_den_neq0 law pos.
case: (law_den_div law q qin) => k Dk.
have k0 : toR k != 0 :> R by apply: toR_neq0 => E; apply: D0; rewrite Dk E.
have q2 : N.of_nat q.2 <> N0 := of_nat_neq0 q.2 q0.
rewrite /law_wt Dk (N.div_mul _ _ q2).
rewrite !toR_mul !toR_nat /ratR.
by rewrite [toR k * _]mulrC -mulf_div divff // mulr1.
Qed.

(* A law that passes [law_ok] sums to exactly 1. *)
Theorem law_sum1 (k : nat) (law : seq rational) :
  law_ok k law -> \sum_(q <- law) ratR q = 1 :> R.
Proof.
case/and3P=> _ pos /N.eqb_eq S.
rewrite (eq_big_seq _ (fun q qin => ratR_wt law q pos qin)) -mulr_suml.
have -> : \sum_(q <- law) toR (law_wt (law_den law) q) = toR (sumN (law_wts law)) :> R.
  by rewrite toR_sum big_map.
by rewrite S divff //; apply: toR_neq0; exact: law_den_neq0.
Qed.

Lemma law_den_R0 (k : nat) (law : seq rational) : law_ok k law -> toR (law_den law) != 0 :> R.
Proof. by case/and3P=> _ pos _; apply: toR_neq0; exact: law_den_neq0. Qed.

End ToR.

(* Sums over the ordinals 'I_k and over iota 0 k. *)
Lemma sum_ord_iota {R : numFieldType} (k : nat) (Fn : nat -> R) :
  \sum_(e < k) Fn e = \sum_(e <- iota 0 k) Fn e.
Proof.
have -> : iota 0 k = index_iota 0 k by rewrite /index_iota subn0.
by rewrite big_mkord.
Qed.

Lemma prod_ord_iota {R : numFieldType} (k : nat) (Fn : nat -> R) :
  \prod_(e < k) Fn e = \prod_(e <- iota 0 k) Fn e.
Proof.
have -> : iota 0 k = index_iota 0 k by rewrite /index_iota subn0.
by rewrite big_mkord.
Qed.

(* (a / D) / (b / D) = a / b. *)
Lemma div_div_same {R : numFieldType} (a b d : R) : d != 0 -> (a / d) / (b / d) = a / b.
Proof. by move=> d0; rewrite invf_div mulrA -(mulrA a) mulVf // mulr1. Qed.
