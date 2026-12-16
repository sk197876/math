(** MK2, Lemma 6.11, p. 18. The density of the linear
    distribution along the coefficient path is the divergence of its
    coordinate flux. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanRankOneInner
  FiniteCoordinates InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP Distributions CurrentMapDifferential EuclideanLebesgueDimensions
  MeasureUP MeasureSubsetIntegral MeasureIntegralUniqueness RealSubsetIntegralAgreement
  SummableRealFunctionUP SymmetricForms EllipticSystemForms.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From MK2 Require Import EllipticOperators EllipticCoordinates.
From MK2 Require Import WeakFluxDivergence.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakEllipticDensity.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation ex := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation r1 i j := (@euclidean_rank_one_hom R m k (ex i) (ey j)).
Local Notation dot := (@euclidean_inner_product R k).
Variable U : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set T)).
Local Notation VT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation dv := (@distribution_value R X Y NX NY GX GY U hU).
Local Notation grad theta := (@current_map_differential R m k U (tv theta)).
Local Notation Sub f a := (is_measure_subset_integral Leb (U : set T) (real_total_integrand f) a%:E).
Variables (A : X -> S_m H R^o 2) (Dz : X -> H) (W : 'I_m -> 'I_k -> X -> R).
Local Notation flux i j := (fun x => elliptic_form_value (A x) (r1 i j) (Dz x)).

Theorem mk2_6_11_T_density_of_weak_flux (S : DD) :
  @mk2_6_2_T_action R m k U hU U A Dz S ->
  (forall i j, has_weak_derivative hU (gt_one_coordinate_multiindex i) (flux i j) (W i j)) ->
  forall theta : VT, Sub (fun x => dot (tv theta x) (@mk2_6_11_weak_flux_density R m k W x)) (dv S theta).
Proof.
move=> hAction hW theta.
have [a [hF hD]] := @mk2_6_11_weak_flux_divergence R m k U hU hUM
  (fun i j => flux i j) W hW theta.
have hT := hAction theta.
rewrite /is_elliptic_energy setIid in hT.
have hB : Sub (fun x => elliptic_form_value (A x) (grad theta x) (Dz x)) (-a).
  apply: (@real_subset_integral_agreement R T Leb U _ _ _ _ hF)=> x hx.
  rewrite mk2_6_4_linear_pairing_components.
  apply: eq_bigr=> i _; apply: eq_bigr=> j _.
  by rewrite mk2_6_4_linear_flux_component mulrC.
have e := EFin_inj (measure_integral_unique hB hT).
by rewrite -(oppr_inj e).
Qed.
End WeakEllipticDensity.
