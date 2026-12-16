(** MK2, Lemma 6.11, p. 18. The signed density of a flux
    given by weak coordinate derivatives gives the equation on
    each compact smooth vector test. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormTopologyAdapters InnerProductUP RealNormUP NormMetric
  HilbertFormCompactness FiniteCoordinates EuclideanRankOneInner EuclideanDistributionMeasureContext NormDifferentialUP
  Distributions SmoothTestRepresentation SmoothTestEvaluation SmoothCompactSet SymmetricForms EllipticSystemForms
  CurrentMapDifferential MeasureUP MeasureSubsetIntegral SummableRealFunctionUP RealSubsetIntegralAgreement.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From MK2 Require Import EllipticCoordinates WeakFluxDivergence.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletSignedWeakEquation.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hy := (@euclidean_inner_product R k).
Variable U : set T.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb U).
Local Notation ex := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation rank i j := (@euclidean_rank_one_hom R m k (ex i) (ey j)).
Local Notation DT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation test := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation hTest := (@distribution_smooth_laws R X Y NX NY GX GY U hU).
Local Notation Sub f a := (is_measure_subset_integral Leb U (real_total_integrand f) a%:E).
Local Notation D theta := (@current_map_differential R m k U theta).

Lemma mk2_6_11_realize_elliptic_system_test (f : X -> Y) :
  is_elliptic_system_test U f -> exists theta : DT, test theta=f.
Proof.
move=> [hf [K [hK [hKU hOff]]]].
have hKT := continuous_compact (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m)) hK.
change (@compact XT ((fun x : X => (x : XT)) @` K)) in hKT.
rewrite image_id in hKT.
pose K0 := @Build_smooth_compact_set R X NX GX U K hKU hKT.
have [theta hTheta] := @smooth_test_represents_compact_function R X Y NX NY GX GY U _ _ hTest K0 f hf hOff.
exists theta; apply: funext=> x.
case: (pselect (U x))=> hx; first exact: hTheta.
have hxK : ~ K x by move=> hxK; exact: hx (hKU x hxK).
rewrite (hOff x hxK).
exact: (smooth_test_value_outside hTest theta hx).
Qed.

Theorem mk2_6_11_signed_weak_flux_equation (a : X -> A) (F : X -> H) (Q : 'I_m -> 'I_k -> X -> R) :
  (forall i j, has_weak_derivative hU (gt_one_coordinate_multiindex i)
      (fun x => elliptic_form_value (a x) (rank i j) (F x)) (Q i j)) ->
  forall theta, is_elliptic_system_test U theta -> exists c : R,
    is_elliptic_energy U a (D theta) F (-c) /\
    Sub (fun x => hy (theta x) (@mk2_6_11_weak_flux_density R m k Q x)) c.
Proof.
move=> hWeak f hf.
have [theta e] := mk2_6_11_realize_elliptic_system_test hf.
subst f.
have [a0 [hF hDens]] := @mk2_6_11_weak_flux_divergence R m k U hU hUM _ Q hWeak theta.
exists a0; split; last exact hDens.
apply: (@real_subset_integral_agreement R T Leb U _ _ _ _ hF)=> x hx.
rewrite mk2_6_4_linear_pairing_components.
apply: eq_bigr=> i _; apply: eq_bigr=> j _.
by rewrite mk2_6_4_linear_flux_component mulrC.
Qed.
End DirichletSignedWeakEquation.
