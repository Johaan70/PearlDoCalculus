(* Phase V, unit V5, R5: the front-door graph of SP08 Fig. 2 (e) (X → Z → Y with the arc
   X ↔ Y, as the hidden-variable DAG U → X, U → Y, X → Z, Z → Y with U latent), the
   front-door criterion for {Z} in it, and the front-door formula
   P(y|do(x)) = ∑_z P(z|x) ∑_{x'} P(y|z, x')P(x') (SP08 p. 1949, reading 23; Pearl09
   eq. (26), p. 116) in every model on it with a positive observed law.
   Sources: rocq/SOURCES.md, section R5.5; readings in rocq/DEFINITIONS.md (22, 23, 49,
   50, 51). *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq path choice.
From mathcomp Require Import fintype fingraph finfun finset bigop ssralg ssrnum order.
From PearlRocq Require Import Graph DSep DSepCheck DepFun Model Factorization.
From PearlRocq Require Import Identifiable Bow Criteria Adjustment.

Unset Printing Implicit Defensive.

(* ---------------------------------------------------------------------------- *)
(* The graph.                                                                   *)

(* The vertices: U = 0 (latent), X = 1, Z = 2, Y = 3 (reading 50). *)
Definition fU : 'I_4 := @Ordinal 4 0 isT.
Definition fX : 'I_4 := @Ordinal 4 1 isT.
Definition fZ : 'I_4 := @Ordinal 4 2 isT.
Definition fY : 'I_4 := @Ordinal 4 3 isT.

Lemma fd_cases (v : 'I_4) : [\/ v = fU, v = fX, v = fZ | v = fY].
Proof.
case: v => [[|[|[|[|m]]]] Hm].
- by constructor 1; apply: val_inj.
- by constructor 2; apply: val_inj.
- by constructor 3; apply: val_inj.
- by constructor 4; apply: val_inj.
- by exfalso; rewrite !ltnS ltn0 in Hm.
Qed.

(* The front-door graph, SP08 p. 1949: "The front-door criterion holds in the graph shown
   in Fig. 2 (e)"; Fig. 2 (e): X → Z, Z → Y, X ↔ Y. The arc X ↔ Y is the latent vertex U
   with the edges U → X and U → Y (RERS p. 344; reading 12). *)
Definition fd_edge (a b : 'I_4) : bool :=
  (nat_of_ord a, nat_of_ord b) \in [:: (0, 1); (0, 3); (1, 2); (2, 3)].

Definition fdG : graph 4 := Graph fd_edge [set fU].

Lemma fd_edge_lt (a b : 'I_4) : fd_edge a b -> (a < b)%N.
Proof. by apply/implyP; case: (fd_cases a) => ->; case: (fd_cases b) => ->. Qed.

Theorem fdG_acyclic : acyclic fdG.
Proof. by apply: acyclic_rank; exact: fd_edge_lt. Qed.

Lemma fd_latent : latent fdG = [set fU].
Proof. by []. Qed.

Lemma fd_observed : observed fdG = ~: [set fU].
Proof. by []. Qed.

Lemma fd_paU : pa fdG fU = set0.
Proof. by apply/setP => w; rewrite in_pa in_set0; case: (fd_cases w) => ->. Qed.

Lemma fd_paZ : pa fdG fZ = [set fX].
Proof. by apply/setP => w; rewrite in_pa !inE; case: (fd_cases w) => ->. Qed.

Lemma fd_paY : pa fdG fY = [set fU; fZ].
Proof. by apply/setP => w; rewrite in_pa !inE; case: (fd_cases w) => ->. Qed.

Theorem fdG_latent_exogenous : latent_exogenous fdG.
Proof.
apply/forall_inP => l; rewrite fd_latent in_set1 => /eqP ->.
by rewrite fd_paU eqxx.
Qed.

(* {Z} satisfies the front-door criterion relative to (X, Y), as read in reading 22: X,
   Y, Z are distinct, Z is observed, and the three path conditions are decided by the
   computable checks. *)
Theorem fdG_frontdoor : frontdoor_criterion fdG [set fX] [set fY] [set fZ].
Proof.
split.
- by apply: disjoint3_set1; rewrite ?inE; vm_compute.
- by rewrite sub1set fd_observed !inE.
- have H := interceptP fdG [:: fX] [:: fY] [:: fZ].
  rewrite !set_seq1 in H.
  by apply/H; vm_compute.
- have H := backdoor_blockedP fdG [:: fX] [:: fZ] [::].
  rewrite !set_seq1 set_seq0 in H.
  by apply/H; vm_compute.
- have H := backdoor_blockedP fdG [:: fZ] [:: fY] [:: fX].
  rewrite !set_seq1 in H.
  by apply/H; vm_compute.
Qed.

(* SP08's first condition read literally also holds: {Z} blocks every front-door path
   from X to Y (reading 22, condition (a)). *)
Theorem fdG_frontdoor_paths : frontdoor_blocked fdG [set fX] [set fY] [set fZ].
Proof.
have H := frontdoor_blockedP fdG [:: fX] [:: fY] [:: fZ].
rewrite !set_seq1 in H.
by apply/H; vm_compute.
Qed.

(* No set satisfies the back-door criterion relative to (X, Y): the back-door path
   X ← U → Y passes through the latent U only (SP08 p. 1949: "it is sometimes possible
   to identify the effect of X on Y even in the presence of such a confounder"; Pearl09
   p. 116: "there exists no sufficient set for adjustment"). *)
Theorem fdG_no_backdoor S : ~ backdoor_criterion fdG [set fX] [set fY] S.
Proof.
case=> _ sub _ H.
have bp : backdoor_path fdG fX fY [:: (false, fU); (true, fY)] by vm_compute.
have := H fX fY _ (set11 fX) (set11 fY) bp.
rewrite blocks_pair => /orP [/andP [_ US] | /and3P [] //].
have := subsetP sub fU US.
by rewrite fd_observed !inE eqxx.
Qed.

(* Set facts used by the formula. *)
Lemma fd_Z_offU : [set fZ] :|: pa fdG fZ \subset ~: [set fU].
Proof.
by rewrite fd_paZ; apply/subsetP => w; rewrite !inE; case: (fd_cases w) => ->.
Qed.

Lemma fd_U_offX : [set fU] :|: pa fdG fU \subset ~: [set fX].
Proof.
by rewrite fd_paU; apply/subsetP => w; rewrite !inE; case: (fd_cases w) => ->.
Qed.

Lemma fd_Y_offX : [set fY] :|: pa fdG fY \subset ~: [set fX].
Proof.
by rewrite fd_paY; apply/subsetP => w; rewrite !inE; case: (fd_cases w) => ->.
Qed.

Lemma fd_notUZ : ~: [set fU; fZ] = [set fX] :|: [set fY].
Proof. by apply/setP => w; rewrite !inE; case: (fd_cases w) => ->. Qed.

Lemma fd_UZdZ : [set fU; fZ] :\ fZ = [set fU].
Proof. by apply/setP => w; rewrite !inE; case: (fd_cases w) => ->. Qed.

Lemma fd_UXdX : [set fU; fX] :\ fX = [set fU].
Proof. by apply/setP => w; rewrite !inE; case: (fd_cases w) => ->. Qed.

Lemma fd_UXdU : [set fU; fX] :\ fU = [set fX].
Proof. by apply/setP => w; rewrite !inE; case: (fd_cases w) => ->. Qed.

Lemma fd_Z_UZ : fZ \in [set fU; fZ]. Proof. by rewrite !inE. Qed.
Lemma fd_X_UX : fX \in [set fU; fX]. Proof. by rewrite !inE. Qed.
Lemma fd_U_UX : fU \in [set fU; fX]. Proof. by rewrite !inE. Qed.

Lemma fd_X_obs : [set fX] \subset observed fdG.
Proof. by rewrite sub1set fd_observed !inE. Qed.

Lemma fd_ZX_obs : [set fZ; fX] \subset observed fdG.
Proof.
by apply/subsetP => w; rewrite fd_observed !inE; case: (fd_cases w) => ->.
Qed.

Lemma fd_YZX_obs : [set fY] :|: [set fZ; fX] = observed fdG.
Proof. by apply/setP => w; rewrite fd_observed !inE; case: (fd_cases w) => ->. Qed.

(* ---------------------------------------------------------------------------- *)
(* The formula.                                                                 *)

Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FrontDoorFormula.
Variable R : numFieldType.

Lemma prod_fd (F : 'I_4 -> R) : \prod_(v : 'I_4) F v = F fU * (F fX * (F fZ * F fY)).
Proof.
transitivity (F fU * (F fX * (F fZ * (F fY *
  \prod_(v | true && (v != fU) && (v != fX) && (v != fZ) && (v != fY)) F v)))).
  by rewrite (bigD1 fU) // (bigD1 fX) // (bigD1 fZ) // (bigD1 fY).
rewrite big_pred0 ?mulr1 // => v.
by case: (fd_cases v) => ->.
Qed.

Lemma prod_fd_notX (F : 'I_4 -> R) :
  \prod_(v | v \notin [set fX]) F v = F fU * (F fZ * F fY).
Proof.
have -> : \prod_(v | v \notin [set fX]) F v = \prod_(v | v != fX) F v.
  by apply: eq_bigl => v; cbv beta; rewrite in_set1.
transitivity (F fU * (F fZ * (F fY *
  \prod_(v | (v != fX) && (v != fU) && (v != fZ) && (v != fY)) F v))).
  by rewrite (bigD1 fU) // (bigD1 fZ) // (bigD1 fY).
rewrite big_pred0 ?mulr1 // => v.
by case: (fd_cases v) => ->.
Qed.

Variable M : pcm R fdG.

(* Two sums over the values u of the latent U, around the assignment b:
   fdS b = ∑_u P(u) P(x_b | u) P(y_b | u, z_b) and fdT b = ∑_u P(u) P(y_b | u, z_b),
   with the kernels of R3 as the factors (reading 16). *)
Definition fdS (b : assignment M) : R :=
  \sum_(b' | agree (~: [set fU]) b' b)
    kernel M fU b' * (kernel M fX b' * kernel M fY b').

Definition fdT (b : assignment M) : R :=
  \sum_(b' | agree (~: [set fU]) b' b) kernel M fU b' * kernel M fY b'.

(* The observed law: P(x, z, y) = P(z | x) fdS. *)
Lemma fd_prob_obs (b : assignment M) :
  prob M (observed fdG) b = kernel M fZ b * fdS b.
Proof.
rewrite prob_marginal fd_observed /fdS mulr_sumr; apply: eq_bigr => b' Hb'; cbv beta.
rewrite (factorization M b' fdG_acyclic) prod_fd; cbv beta.
rewrite (kernel_off fd_Z_offU Hb').
by rewrite [kernel M fX b' * _]mulrCA mulrCA.
Qed.

(* P(z, x) = P(z | x) P(x). *)
Lemma fd_prob_ZX (b : assignment M) :
  prob M [set fZ; fX] b = kernel M fZ b * prob M [set fX] b.
Proof. by rewrite -fd_paZ (prob_parents_kernel M fZ b fdG_acyclic). Qed.

(* P(y | z, x) P(x) = fdS. *)
Lemma fd_cond_YZX (P : positive_law M) (b : assignment M) :
  cond M [set fY] [set fZ; fX] b * prob M [set fX] b = fdS b.
Proof.
have := positive_prob (a := b) P fd_ZX_obs.
rewrite fd_prob_ZX => /lt0r_neq0; rewrite mulf_eq0 negb_or => /andP [k0 p0].
by rewrite /cond fd_YZX_obs fd_prob_obs fd_prob_ZX div_cancel.
Qed.

(* ∑_{x'} fdS = fdT: the kernel of X sums to 1 over the values of X. *)
Lemma fd_sum_x (b : assignment M) :
  \sum_(t : value M fX) fdS (upd b fX t) = fdT b.
Proof.
transitivity (\sum_(b' | agree (~: [set fU; fX]) b' b)
                kernel M fU b' * (kernel M fX b' * kernel M fY b')).
  by rewrite (sum_peel _ fX b _ fd_X_UX) fd_UXdX.
rewrite (sum_peel _ fU b _ fd_U_UX) fd_UXdU /fdT (sum_agree1 fU b).
apply: eq_bigr => t _; cbv beta.
transitivity (\sum_(b' | agree (~: [set fX]) b' (upd b fU t))
  (kernel M fU (upd b fU t) * kernel M fY (upd b fU t)) * kernel M fX b').
  apply: eq_bigr => b' Hb'; cbv beta.
  by rewrite (kernel_off fd_U_offX Hb') (kernel_off fd_Y_offX Hb') mulrCA mulrC.
by rewrite -mulr_sumr (sum_kernel1 M fX (upd b fU t) fdG_acyclic) mulr1.
Qed.

(* The interventional side: P_x(y) = ∑_z P(z | x) fdT, by the truncated
   factorization (Pearl09 eq. (17)). *)
Lemma fd_Pdo (a : assignment M) :
  Pdo M [set fX] a [set fY] a
    = \sum_(z : value M fZ) kernel M fZ (upd a fZ z) * fdT (upd a fZ z).
Proof.
rewrite (Pdo_truncated M [set fX] [set fY] a a fdG_acyclic).
transitivity (\sum_(b | agree (~: [set fU; fZ]) b a)
                kernel M fU b * (kernel M fZ b * kernel M fY b)).
  apply: eq_big => [b | b _]; cbv beta.
    by rewrite fd_notUZ agreeU andbC.
  exact: (prod_fd_notX (fun v => kernel M v b)).
rewrite (sum_peel _ fZ a _ fd_Z_UZ) fd_UZdZ.
apply: eq_bigr => z _; cbv beta.
rewrite /fdT mulr_sumr; apply: eq_bigr => b Hb; cbv beta.
by rewrite (kernel_off fd_Z_offU Hb) mulrCA.
Qed.

(* The front-door formula, SP08 p. 1949: "P(y|do(x)) = ∑_z P(y|do(z))P(z|do(x)) [...]
   the first term is identifiable by the back-door criterion and equal to
   ∑_z P(y|z, x)P(x), while the second term is equal to P(z|x)", with the sum of the
   first term over x' (reading 23); Pearl09 eq. (26), p. 116. In every model on the
   front-door graph with a positive observed law (reading 51), for every number field R
   and all finite value sets, those of the latent U and of the background variables
   included. The values x and y are read off one assignment a; the sums run over the
   values z of Z and x' of X (reading 49). *)
Theorem frontdoor_formula (a : assignment M) : positive_law M ->
  Pdo M [set fX] a [set fY] a =
  \sum_(z : value M fZ) cond M [set fZ] [set fX] (upd a fZ z)
    * (\sum_(x' : value M fX) cond M [set fY] [set fZ; fX] (upd (upd a fZ z) fX x')
                              * prob M [set fX] (upd (upd a fZ z) fX x')).
Proof.
move=> P; rewrite fd_Pdo; apply: eq_bigr => z _; cbv beta.
rewrite (eq_bigr _ (fun t _ => fd_cond_YZX P (upd (upd a fZ z) fX t))) fd_sum_x.
have nz : prob M (pa fdG fZ) (upd a fZ z) != 0.
  by apply: lt0r_neq0; apply: (positive_prob P); rewrite fd_paZ fd_X_obs.
by rewrite (kernel_cond M fZ (upd a fZ z) fdG_acyclic nz) fd_paZ.
Qed.

(* The same, for x and y given by two assignments: a is y with its value at X replaced
   by that of x. *)
Corollary frontdoor_formula_xy (x y : assignment M) : positive_law M ->
  let a := upd y fX (x fX) in
  Pdo M [set fX] x [set fY] y =
  \sum_(z : value M fZ) cond M [set fZ] [set fX] (upd a fZ z)
    * (\sum_(x' : value M fX) cond M [set fY] [set fZ; fX] (upd (upd a fZ z) fX x')
                              * prob M [set fX] (upd (upd a fZ z) fX x')).
Proof.
move=> P a.
transitivity (Pdo M [set fX] a [set fY] a); last exact: (frontdoor_formula _ P).
apply: (Pdo_agree _ _ _ _ _ _ _ fdG_acyclic).
  by rewrite agree1 /a upd_eq eqxx.
by rewrite agree1 /a upd_neq ?eqxx.
Qed.

End FrontDoorFormula.
