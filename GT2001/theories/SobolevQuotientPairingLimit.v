(** Gilbarg and Trudinger (2001), Lemma 7.24, p. 169.
    The backward difference quotient of a compact smooth test can
    be passed through integration against a summable field. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric EuclideanLebesgueDimensions FiniteCoordinates
  NormDifferentialUP Distributions DistributionIteratedDerivative SymmetricMonomialTuples
  LpConjugatePair MeasureUP MeasureIntegralUP MeasureIntegralUniqueness
  SummableRealFunctionUP SummableRealArithmetic TotalScalarLpUP TotalScalarLpFiniteSeminorm
  TotalScalarPairingValue TotalScalarPairing TotalLpPairingBound
  FunctionLatticeSeminormUP VectorDaniellPairingMeasurability.
From GT2001 Require Import SobolevTraceGradientApproximation.
From GT2001 Require Import SobolevCompactTestLp SobolevQuotientIntegration SobolevTestQuotientUniform.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PairingLimit.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation ex := (@coordinate_basis R n).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU E ev hE D hD).
Local Notation diff j theta := (Q (symmetric_monomial_tuple ex (gt_one_coordinate_multiindex j)) theta).
Local Notation delta := (@gt_7_24_difference_quotient R n).
Local Notation Pair f g := (total_scalar_pairing Leb f g).
Local Notation L p := (total_scalar_lp Leb p%:E).
Variables (p q : R) (u : X -> R).

Theorem gt_7_24_smooth_test_quotient_pairing_limit (theta : DT) (j : 'I_n) :
  is_lp_conjugate_pair q%:E p%:E -> L p u -> total_scalar_lp Leb 1 u ->
  forall epsilon : R, 0 < epsilon -> exists d : R, 0 < d /\ forall t,
    0 < `|t| < d ->
    `|Pair (tv theta) (delta (ex j) t u) + Pair (tv (diff j theta)) u| < epsilon.
Proof.
move=> hC hu hu1 eps he.
have hq : 1 <= q by move: (lp_conjugate_pair_admissible hC).1; rewrite lee_fin.
pose f := tv theta.
pose df := tv (diff j theta).
have hf := @gt_7_24_smooth_test_global_lp R n U hU theta q hq.
have hdf := @gt_7_24_smooth_test_global_lp R n U hU (diff j theta) q hq.
pose a := finite_total_scalar_lp_norm Leb 1 u.
have hA := @total_scalar_lone_absolute_integral R T Leb hm u hu1.
have ha : 0 <= a := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws hm 1) hu1.
have ha1 : 0 < a+1 by apply: lt_le_trans ltr01 _; rewrite lerDr.
pose eta := eps/(a+1).
have heta : 0 < eta by rewrite /eta divr_gt0.
have [d [hd hF]] := @gt_7_24_smooth_test_difference_quotient_uniform R n U hU theta j eta heta.
exists d; split=> // t ht.
rewrite (@gt_7_24_difference_quotient_pairing R n p q (ex j) t u f hC hu hf).
pose g := delta (ex j) (-t) f.
have hg := @gt_7_24_difference_quotient_in_lp R n q (ex j) (-t) f hf.
have hIG := (@total_lp_pairing_specification_and_bound R T Leb hm q%:E p%:E g u hC hg hu).1.
have hID := (@total_lp_pairing_specification_and_bound R T Leb hm q%:E p%:E df u hC hdf hu).1.
have hErr := @real_total_integral_subtract R T Leb hm _ _ _ _ hIG hID.
have eErr : (fun x : T => g x*u x-df x*u x) = (fun x : T => (g x-df x)*u x).
  by apply: funext=> x; rewrite mulrBl.
rewrite eErr in hErr.
have hDom x : `|(g x-df x)*u x| <= eta*`|u x|.
  rewrite normrM; apply: (@ler_wpM2r R `|u x| (normr_ge0 _)).
  have htN : 0 < `|-t| < d by rewrite normrN.
  exact: ltW (hF (-t) htN x).
have hScaled := @real_total_integral_scale R T Leb hm _ _ eta hA.
have [b [hb hB]] := @real_total_dominated_integral R T Leb hm _ _ _ hErr.1 hScaled hDom.
have eb := EFin_inj (measure_integral_unique hb hErr).
rewrite eb in hB.
have hSmall : eta*a < eps.
  have e : eta*(a+1)=eps by rewrite /eta divfK ?gt_eqF.
  by rewrite -e (ltr_pM2l heta) ltrDl.
have e : -Pair g u+Pair df u = -(Pair g u-Pair df u) by rewrite opprB addrC.
rewrite -/g -/df e normrN.
exact: le_lt_trans hB hSmall.
Qed.
End PairingLimit.
