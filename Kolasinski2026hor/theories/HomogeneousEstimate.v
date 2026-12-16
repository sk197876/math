(** MK2, Lemma 6.31, pp. 28–29. Quarter-radius estimates from
    the homogeneous part of Theorem 6.29. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts EuclideanRankOneInner InnerProductUP
  InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness
  RealNormUP NormMetric CoveringFamilyUP MetricClosedBalls
  ContinuousMultilinearSealed ContinuousMultilinearNorm SymmetricForms
  SymmetricOperatorNorm EllipticSystemForms EllipticRankOneBounds Bilinear
  ProductInner RegularityStatement HoStatement HoQ2Setup HoScaledNormLaws
  CurrentMapDifferential
  RealPower RealPowerExponentOrder HolderConstant.
From MK2 Require Import LegendreSet HigherOrderEstimates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HomogeneousEstimate.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation D := (@current_map_differential R m k).
Local Notation B := (@metric_closed_ball R T).
Local Notation Bo := (@metric_open_ball R T).
Local Notation P := ((X * Y) * H)%type.
Local Notation ZN j :=
  (@ContinuousMultilinear.norm R j X Y NX NY GX GY).
Local Notation hZ j :=
  (@ContinuousMultilinear.laws R j X Y NX NY GX GY).

(** Source for [mk2_6_31_hessian_bounds]: the Hessian inequalities
    in Lemma 6.31, p. 29, put the Hessian in W(lambda/2, 2/lambda).
    The upper bound on the diagonal gives the operator norm bound
    by Cauchy's inequality for the positive Hessian form. *)
Lemma mk2_6_31_hessian_bounds (A : S_m H R^o 2) (lam : R) :
  0 < lam ->
  (forall t, lam * NH t ^+ 2 <= elliptic_form_value A t t <=
    lam^-1 * NH t ^+ 2) ->
  mk2_6_19_W (lam / 2) (2 * lam^-1) A.
Proof.
move=> hlam hQ.
have hSym := elliptic_form_symmetric_bilinear A.
have hB : is_inner_product (elliptic_form_value A).
  constructor; [exact: hSym.1 | exact: hSym.2 |].
  move=> t; case: (eqVneq t 0)=> [->|ht].
    by rewrite (bil0l hSym.1) ltxx.
  have hpos : 0 < lam * NH t ^+ 2 by rewrite mulr_gt0 ?exprn_gt0 ?inner_norm_gt0.
  by rewrite (lt_le_trans hpos (andP (hQ t)).1).
apply/mk2_6_19_ho_legendre_set; split.
  exists lam; split.
    by rewrite ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
  move=> v y.
  by rewrite -mulrA -elliptic_rank_one_norm_squared; exact: (andP (hQ _)).1.
apply: (@le_lt_trans _ _ (lam^-1)%:E); last first.
  by rewrite lte_fin mulr_natl mulr2n ltrDl invr_gt0.
have hl0 : 0 <= lam^-1 by rewrite invr_ge0; exact: ltW.
have hRoot : 0 <= Num.sqrt (lam^-1) by exact: sqrtr_ge0.
have hUnit t : NH t <= 1 -> inner_norm hB t <= Num.sqrt (lam^-1).
  move=> ht.
  rewrite -(ler_sqr (inner_norm_nonnegative hB t) hRoot)
    (@inner_norm_sqr _ _ _ hB) sqr_sqrtr //.
  apply: le_trans (andP (hQ t)).2 _.
  have hSq : NH t ^+ 2 <= 1.
    by rewrite -[X in _ <= X](@expr1n R 2%N)
      (ler_sqr (inner_norm_nonnegative hH t) (@ler01 R)).
  by move: (ler_wpM2l hl0 hSq); rewrite mulr1.
apply/(symmetric_operator_norm_bound _ _ _).
move=> /tupleP [x t]; case/tupleP: t=> y t; rewrite (tuple0 t)=> ht.
have hx := ht ord0.
have hy := ht ord_max.
change (is_true (NH x <= 1)) in hx.
change (is_true (NH y <= 1)) in hy.
change (is_true (`|elliptic_form_value A x y| <= lam^-1)).
apply: le_trans (inner_cauchy hB x y) _.
rewrite -(sqr_sqrtr hl0) expr2.
exact: (ler_pM (inner_norm_nonnegative hB x) (inner_norm_nonnegative hB y)
  (hUnit x hx) (hUnit y hy)).
Qed.

(** Source for [mk2_6_31_quarter_sum]: the sum on the left of the
    estimate in Lemma 6.31, p. 28. Keep the differentiation domain
    (U(b,rho)), use (r=2 rho) in the weights, and (rho/2=r/4)
    as the radius of the closed ball. *)
Definition mk2_6_31_quarter_sum (f : X -> Y) (b : T) (rho : R) (q : nat) :=
  (\sum_(1 <= p < q.+1) ((2 * rho) ^+ p.-1)%:E *
    @ho_scaled_norm R T (ho_jet_metric R m k p) (ZN p)
      (regularity_jet hY (Bo b rho) f p : T -> ho_jet_metric R m k p)
      (B b (rho / 2)) (2 * rho) (1 / 2))%E.

(** Source for [mk2_6_31_quarter_sum_bound]: the last step of the
    proof of Lemma 6.31, p. 29. Each summand gains at most (2^p)
    on replacing the weights (rho) by (r). *)
Lemma mk2_6_31_quarter_sum_bound (f : X -> Y) (b : T) (rho : R) (q : nat) :
  0 < rho ->
  (mk2_6_31_quarter_sum f b rho q <=
    (2 ^+ q)%:E * ho_derivative_sum f b rho (rho / 2) (1 / 2) q)%E.
Proof.
move=> hrho.
have hCenter : B b (rho / 2) b.
  by rewrite /metric_closed_ball /= mdistxx divr_ge0 ?ler0n // ltW.
have hN p z : 0 <= ZN p z :=
  real_seminorm_nonnegative (continuous_multilinear_norm_is_norm GY (hZ p)).1 z.
pose F p t := @ho_scaled_norm R T (ho_jet_metric R m k p) (ZN p)
  (regularity_jet hY (Bo b rho) f p : T -> ho_jet_metric R m k p)
  (B b (rho / 2)) t (1 / 2).
have hF p : (0 <= F p rho)%E.
  rewrite /F /ho_scaled_norm; apply: adde_ge0.
    apply: le_trans (_ : (ZN p (regularity_jet hY (Bo b rho) f p b))%:E <= _)%E.
      by rewrite lee_fin; exact: hN.
    by apply: ereal_sup_ubound; exists b.
  apply: mule_ge0; first by rewrite lee_fin; exact: real_power_nonnegative.
  exact: holder_constant_nonnegative.
have hPower : real_power (2 * rho) (1 / 2) <= 2 * real_power rho (1 / 2).
  rewrite (@real_power_product R 2 rho (1 / 2) (ler0n R 2) (ltW hrho)).
  apply: ler_wpM2r; first exact: real_power_nonnegative.
  have h2 : (1 : R) <= 2 by rewrite ler1n.
  have hd : (1 / 2 : R) <= 1 by rewrite ler_pdivrMr ?ltr0n // mul1r.
  by move: (real_power_exponent_order_above_one h2 hd);
    rewrite real_power_one_exponent ?ler0n.
have hWeight p : (F p (2 * rho)%R <= (2 : R)%:E * F p rho)%E.
  apply: ho_scaled_norm_weight hCenter _ hPower.
    exact: hN.
  by rewrite ler1n.
rewrite /mk2_6_31_quarter_sum /ho_derivative_sum -/F ge0_sume_distrr; last first.
  move=> p _; apply: mule_ge0; last exact: hF.
  by rewrite lee_fin; exact: exprn_ge0 (ltW hrho).
rewrite !big_seq; apply: lee_sum=> p.
rewrite mem_index_iota=> /andP[hp0 hpq].
have hw0 : (0 <= (((2 * rho) ^+ p.-1)%R)%:E)%E.
  by rewrite lee_fin; apply: exprn_ge0; exact: mulr_ge0 (ler0n R 2) (ltW hrho).
apply: le_trans (lee_wpmul2l hw0 (hWeight p)) _.
have hp : (p <= q)%N := hpq.
have hFactor : (2 * rho)^+p.-1 * 2 = 2 ^+ p * rho ^+ p.-1.
  have hTwo : (2 : R)^+p = 2 ^+ p.-1 * 2 by rewrite -exprSr prednK.
  by rewrite exprMn mulrAC hTwo.
rewrite [X in (X <= _)%E]muleA -EFinM hFactor EFinM -muleA.
apply: lee_wpmul2r.
  apply: mule_ge0; last exact: hF.
  by rewrite lee_fin; exact: exprn_ge0 (ltW hrho).
by rewrite lee_fin ler_weXn2l ?ler1n.
Qed.

(** Source for [mk2_6_31_from_homogeneous_data]: the proof of Lemma
    6.31 after the integrand and the half-radius data have been prepared.
    The smallness threshold is independent of the order (q). *)
Theorem mk2_6_31_from_homogeneous_data (c M : R) :
  (0 < m)%N -> 0 < c -> c < M ->
  exists eps : R, 0 < eps /\
  forall q : nat, (2 <= q)%N ->
  exists Gamma : R -> R,
  forall (V : set P) (G : P -> R^o) (U : set X) (f : X -> Y)
      (A : X -> S_m H R^o 2) (b : T) (rho : R) (Z : set P)
      (alpha : nat -> R) (eta : R),
    0 < rho -> ho_hypotheses c M q V G U f (1 / 2) A b rho Z alpha ->
    (forall z w : P, V z -> V w -> z.2 = w.2 -> G z = G w) ->
    0 <= alpha 3%N -> alpha 3%N * eta <= eps -> eta <= 1 ->
    (ho_E U f b rho (1 / 2) <= eta%:E)%E ->
    (mk2_6_31_quarter_sum f b rho q <=
      (Gamma (ho_lambda_zero alpha q))%:E * ho_E U f b rho (1 / 2))%E.
Proof.
move=> hm hc hcM.
have hd0 : (0 < 1 / 2 :> R) by rewrite divr_gt0 ?ltr0n.
have hd1 : (1 / 2 < 1 :> R) by rewrite ltr_pdivrMr ?ltr0n // mul1r ltr1n.
have [eps [heps hOrder]] := @mk2_6_29_quantitative_regularity R m k hm
  c M (1 / 2) hc hcM hd0 hd1.
exists eps; split=> // q hq.
have [Delta [Delta0 hApply]] := hOrder q hq.
exists (fun x => 2 ^+ q * Delta0 x).
move=> V G U f A b rho Z alpha eta hrho hHyp hG ha he hEta hLarge.
have [E [hE [_ hHom]]] := hApply V G U f A b rho Z alpha hHyp.
have hEeta : E <= eta by move: hLarge; rewrite hE lee_fin.
have hEps : alpha 3%N * E <= eps := le_trans (ler_wpM2l ha hEeta) he.
have [_ hConclusion] := hHom hG.
have [_ [_ hHalf]] := hConclusion hEps (le_trans hEeta hEta).
apply: le_trans (mk2_6_31_quarter_sum_bound f b q hrho) _.
rewrite hE EFinM -muleA -EFinM.
apply: lee_wpmul2l hHalf.
by rewrite lee_fin exprn_ge0 ?ler0n.
Qed.

(** Source for [mk2_6_31_initial_bound]: Lemma 6.31, p. 29.
    The initial norm on the closed half-radius ball is controlled by
    the gradient norm in the hypothesis on the original open ball. *)
Lemma mk2_6_31_initial_bound (f : X -> Y) (b : T) (r : R) :
  0 < r ->
  (ho_E (Bo b r) f b (r / 2) (1 / 2) <=
    @ho_scaled_norm R T TH NH (D (Bo b r) f) (Bo b r) r (1 / 2))%E.
Proof.
move=> hr.
have hHalf0 : 0 < r / 2 by rewrite divr_gt0 ?ltr0n.
have hHalf : r / 2 < r by rewrite ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
rewrite /ho_E; apply: ho_scaled_norm_le (ltW hHalf0) (ltW hHalf) _.
  by move=> x hx; exact: le_lt_trans hx hHalf.
by rewrite divr_gt0 ?ltr0n.
Qed.

(** Source for [mk2_6_31_order_independent_threshold]: Lemma 6.31,
    p. 29. Choose eta0 using only the cubic derivative bound and the
    smallness constant of the homogeneous estimate. *)
Lemma mk2_6_31_order_independent_threshold (a3 eps : R) :
  0 <= a3 -> 0 < eps ->
  exists eta0 : R, 0 < eta0 /\ eta0 < 1 /\
  forall eta, eta <= eta0 -> a3 * eta <= eps /\ eta <= 1.
Proof.
move=> ha heps.
have hDen : 0 < 1 + a3 by apply: lt_le_trans ltr01 _; rewrite lerDl.
have hHalf : 0 < (1 / 2 : R) by rewrite divr_gt0 ?ltr0n.
have hHalf1 : (1 / 2 : R) < 1 by rewrite ltr_pdivrMr ?ltr0n // mul1r ltr1n.
exists (Num.min (1 / 2) (eps / (1 + a3))); split.
  by rewrite lt_min hHalf divr_gt0.
have hMin1 : Num.min (1 / 2) (eps / (1 + a3)) <= 1 / 2.
  by rewrite ge_min lexx.
have h1 := le_lt_trans hMin1 hHalf1.
split=> // eta hEta; split; last exact: le_trans hEta (ltW h1).
have hMin2 : Num.min (1 / 2) (eps / (1 + a3)) <= eps / (1 + a3).
  by rewrite ge_min lexx orbT.
have hEta' := le_trans hEta hMin2.
apply: le_trans (ler_wpM2l ha hEta') _.
have hCoef : a3 <= 1 + a3 by rewrite lerDr ler01.
rewrite mulrA ler_pdivrMr // (mulrC a3 eps).
exact: (ler_wpM2l (ltW heps) hCoef).
Qed.

(** Source for [mk2_6_31_quarter_estimate_prepared]: Lemma 6.31,
    p. 29. Apply the homogeneous estimate at rho = r/2 and bound
    its initial norm by eta. The hypotheses on the lifted
    integrand and its jet bounds are supplied as in Theorem 6.29. *)
Theorem mk2_6_31_quarter_estimate_prepared (c M a3 : R) :
  (0 < m)%N -> 0 < c -> c < M -> 0 <= a3 ->
  exists eta0 : R, 0 < eta0 /\ eta0 < 1 /\
  forall q : nat, (2 <= q)%N ->
  exists Gamma : R -> R,
  forall (V : set P) (G : P -> R^o) (f : X -> Y) (A : X -> S_m H R^o 2)
      (b : T) (r : R) (Z : set P) (alpha : nat -> R) (eta : R),
    0 < r -> eta <= eta0 -> alpha 3%N = a3 ->
    ho_hypotheses c M q V G (Bo b r) f (1 / 2) A b (r / 2) Z alpha ->
    (forall z w : P, V z -> V w -> z.2 = w.2 -> G z = G w) ->
    (@ho_scaled_norm R T TH NH (D (Bo b r) f) (Bo b r) r (1 / 2) <= eta%:E)%E ->
    (mk2_6_31_quarter_sum f b (r / 2) q <=
      (Gamma (ho_lambda_zero alpha q) * eta)%:E)%E.
Proof.
move=> hm hc hcM ha.
have [eps [heps hOrder]] := mk2_6_31_from_homogeneous_data hm hc hcM.
have [eta0 [heta0 [heta1 hThreshold]]] := mk2_6_31_order_independent_threshold ha heps.
exists eta0; split=> //; split=> // q hq.
have [Gamma hBound] := hOrder q hq.
exists (fun x => Num.max 0 (Gamma x)).
move=> V G f A b r Z alpha eta hr heta ha3 hHyp hG hInitial.
have [hSmall hEta1] := hThreshold eta heta.
have hrho : 0 < r / 2 by rewrite divr_gt0 ?ltr0n.
have hA3 : 0 <= alpha 3%N by rewrite ha3.
have hEps : alpha 3%N * eta <= eps by rewrite ha3.
have hE := le_trans (mk2_6_31_initial_bound f b hr) hInitial.
have hQ := hBound V G (Bo b r) f A b (r / 2) Z alpha eta
  hrho hHyp hG hA3 hEps hEta1 hE.
apply: le_trans hQ _.
have hCenter : B b (r / 2) b.
  by rewrite /metric_closed_ball /= mdistxx ltW.
have hE0 : (0 <= ho_E (Bo b r) f b (r / 2) (1 / 2))%E.
  apply: le_trans (_ : (NH (D (Bo b r) f b))%:E <= _)%E.
    by rewrite lee_fin; exact: inner_norm_nonnegative.
  exact: ho_scaled_norm_ge_value hCenter.
set C := Gamma (ho_lambda_zero alpha q).
have hC : C <= Num.max 0 C by rewrite le_max lexx orbT.
have hC0 : 0 <= Num.max 0 C by rewrite le_max lexx.
have hUp : (C%:E <= (Num.max 0 C)%:E)%E by rewrite lee_fin.
have hUp0 : (0 <= (Num.max 0 C)%:E)%E by rewrite lee_fin.
rewrite EFinM; exact: (le_trans (lee_wpmul2r hE0 hUp) (lee_wpmul2l hUp0 hE)).
Qed.

End HomogeneousEstimate.
