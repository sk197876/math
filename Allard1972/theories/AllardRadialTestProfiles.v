(** Allard (1972), proof of 5.1(1), p. 445.
    Identify the original compact scalar profiles
    with the one-dimensional Euclidean test space.
    Coordinate differentiation agrees with the actual
    derivative of the scalar profile. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness FiniteCoordinates EuclideanOneCoordinate EuclideanScalarCurveEmbedding
  EuclideanDistributionMeasureContext EuclideanScalarCoordinateMaps
  RealMetricBackground RealNormUP NormMetric Hom NormOpenDomainLaws NormDifferentialUP
  NormRegularity NormClassOneUP NormRegularityLinearMaps NormHigherCurveDerivativeUP NormMetricScaleContinuity
  CompactSupportFunctionUP Distributions SmoothCompactSet SmoothTestSpaces SmoothTestEvaluation
  SmoothFunctionSpaceUP SmoothFunctionSupport SmoothTestRepresentation DistributionDirectionalDerivative
  EllipticScalarGradient EllipticScalarTestValues.
From Allard Require Import AllardRadialScalarCoordinate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialTestProfiles.
Variable R : realType.
Local Notation E := (R_n R 1).
Local Notation P := (@euclidean_inner_productP R 1).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation hN := (inner_norm_real_norm P).
Local Notation XN := (real_norm_metric_space hN).
Local Notation S := (real_line_metric R).
Local Notation hS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation e := (@euclidean_one_embed R).
Local Notation p := (@euclidean_one_project R).
Local Notation KC := (@compactly_supported_continuous_functions R S).
Local Notation basis := (@coordinate_basis R 1 ord0).
Local Notation U := (@setT E).
Local Notation hU := (fun x : E => fun _ : True => norm_full_domain_interior N x).
Local Notation ES := (@distribution_smooth_space R E R^o N NS hN hS U hU).
Local Notation ev := (@distribution_smooth_value R E R^o N NS hN hS U hU).
Local Notation hE := (@distribution_smooth_laws R E R^o N NS hN hS U hU).
Local Notation D := (@distribution_smooth_derivatives R E R^o N NS hN hS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R E R^o N NS hN hS U hU).
Local Notation DT := (smooth_test_space hE).
Local Notation value := (smooth_test_value hE).
Local Notation support := (@smooth_function_support R E R^o N hN U DT value).
Local Notation d := (@distribution_test_directional_derivative R E R^o N NS hN hS U hU ES ev hE D hD basis).

Theorem allard_radial_profile_of_test (phi : DT) :
  let theta t := value phi (e t) in
  let derivative t := value (d phi) (e t) in
  [ /\ norm_class_all_orders hS hS setT theta, KC theta, KC derivative &
    forall t, has_norm_differential NS NS setT theta t (@scalar_coefficient_linear_map R R^o (derivative t)) ].
Proof.
move=> theta derivative.
have smooth_phi := smooth_function_evaluation_smooth hE (smooth_test_inclusion hE phi).
have off_phi x : ~ support phi x -> value phi x = 0.
  move=> outside; case: (pselect (value phi x = 0))=> // nonzero.
  by exfalso; apply: outside; exact: smooth_function_nonzero_in_support Logic.I nonzero.
have [L hL] := (@norm_class_firstP R E R^o N NS hN hS U (value phi)).1 (smooth_phi 1%N).
have actual x := @norm_class_one_differential R E R^o N NS U (value phi) L hL x Logic.I.
have h := @allard_radial_scalar_coordinate R (support phi) (value phi) L
  (smooth_test_support_compact hE phi) smooth_phi off_phi actual.
have derivative_eq : derivative = (fun t => L (e t) basis).
  apply: funext=> t.
  have dval := @elliptic_test_directional_gradient R 1 U hU phi (e t) basis Logic.I.
  have gradient := elliptic_scalar_gradient_correct (actual (e t)).
  exact: (eq_trans dval (congr1 (fun H : Hom E R^o => H basis) gradient)).
by rewrite derivative_eq.
Qed.

Theorem allard_radial_supported_test_of_profile (theta : R^o -> R^o) :
  norm_class_all_orders hS hS setT theta -> KC theta ->
  exists phi : DT, (forall t : S, value phi (e t) = theta t) /\
    support phi `<=` (e : S -> XN) @` real_function_support theta.
Proof.
move=> smooth_theta compact_theta.
have continuous_e : continuous (e : S -> XN).
  have continuous_eX : continuous (e : S -> X).
    apply: (@metric_fixed_lipschitz_continuous R S X e 1 ler01)=> u v.
    by rewrite euclidean_one_scalar_isometry mul1r.
  move=> t; exact: (continuous_comp (continuous_eX t) (@euclidean_distribution_inner_to_norm R 1 (e t))).
pose K : set XN := (e : S -> XN) @` real_function_support theta.
have compact_K : compact K := continuous_compact (continuous_subspaceT continuous_e) compact_theta.2.
pose C := @Build_smooth_compact_set R E N hN U K (fun _ _ => Logic.I) compact_K.
pose f x := theta (p x).
have smooth_f : norm_class_all_orders hN hS U f.
  move=> j.
  exact: (@norm_class_precompose_linear R E R^o R^o N NS NS hN hS hS setT theta
    (euclidean_scalar_coordinate_map ord0) j (euclidean_scalar_coordinate_bounded ord0) (smooth_theta j)).
have off_K x : ~ K x -> f x = 0.
  move=> outside; apply: (@real_function_zero_off_support R S theta (p x))=> hx; apply: outside.
  exists (p x); first exact: hx.
  exact: euclidean_one_projectK.
have [phi values_phi] := @smooth_test_represents_compact_function R E R^o N NS hN hS U ES ev hE
  C f smooth_f off_K.
exists phi; split.
- move=> t; by rewrite (values_phi (e t) Logic.I) /f euclidean_one_embedK.
- apply: (proj2 (smooth_function_compact_support_iff hE C (smooth_test_inclusion hE phi))).
  move=> x not_in_K; change (value phi x = 0).
  by rewrite (values_phi x Logic.I) off_K.
Qed.

Theorem allard_radial_test_of_profile (theta : R^o -> R^o) :
  norm_class_all_orders hS hS setT theta -> KC theta ->
  exists phi : DT, forall t : S, value phi (e t) = theta t.
Proof.
move=> smooth_theta compact_theta.
by have [phi [values_phi _]] := allard_radial_supported_test_of_profile smooth_theta compact_theta; exists phi.
Qed.

End RadialTestProfiles.
