(** Federer (1969), 5.2.6, pp. 540–541. The scalar
    coordinates of a compact vector test are the
    original scalar tests of 4.1.1. Their partials
    agree with the coordinates of the vector derivative. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanCoordinateMetric EuclideanDistributionMeasureContext FieldCoordinateFunctional
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  NormDifferentialLocal NormDifferentialFiniteCalculus NormRegularity NormRegularityLinearMaps
  ContinuousMultilinearSealed ContinuousMultilinearOne NormHigherDifferentialUP NormHigherDifferentialFirst
  SmoothCompactSet SmoothTestSpaces SmoothTestRepresentation SmoothFunctionDerivativesUP
  Distributions TestDirectionalValues CurrentMapDifferential EllipticSystemForms EllipticScalarGradient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section EllipticScalarTestValues.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation XT := (real_norm_metric_space GX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation Z i := (@ContinuousMultilinear.space R i X R^o NX NS GX GS).
Local Notation ze i := (@ContinuousMultilinear.evaluation R i X R^o NX NS GX GS).
Local Notation ZN i := (@ContinuousMultilinear.norm R i X R^o NX NS GX GS).
Local Notation hZ i := (@ContinuousMultilinear.laws R i X R^o NX NS GX GS).
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation DP v := (@distribution_test_directional_derivative R X R^o NX NS GX GS
  U hU E ev hE D hD v).

(** Source for [elliptic_test_directional_gradient]: the
    partial of the scalar test in Federer 5.2.6, p. 541,
    is the derivative of the original test function. *)
Lemma elliptic_test_directional_gradient (p : DT) x v :
  U x -> tv (DP v p) x = elliptic_scalar_gradient U (tv p) x v.
Proof.
move=> hx.
have h := @distribution_test_directional_derivative_value R X R^o NX NS GX GS
  U hU E ev hE D hD v p x hx.
pose a := D 1%N x (smooth_test_inclusion hE p).
have hHigher : has_norm_higher_differential NX (fun i => ze i) (fun i => ZN i)
    U (tv p) 1%N x a.
  exact: (@smooth_derivative_exact R X R^o NX NS GX GS U E ev D hD
    1%N (smooth_test_inclusion hE p) x hx).
have hFirst := (@norm_higher_differential_first R X R^o NX NS GX GS
  (fun i => Z i) (fun i => ze i) (fun i => ZN i) (fun i => hZ i) U (tv p) x a).1 hHigher.
rewrite (elliptic_scalar_gradient_correct hFirst).
exact: h.
Qed.

(** Source for [elliptic_system_test_scalar_coordinates]:
    the component tests theta_j used in the weak equation
    in Federer 5.2.6, p. 540, come from the original
    vector test on the same open set. *)
Theorem elliptic_system_test_scalar_coordinates (theta : X -> Y) :
  is_elliptic_system_test U theta ->
  exists p : 'I_k -> DT,
    (forall x j, U x -> tv (p j) x = theta x j) /\
    forall x j v, U x ->
      tv (DP v (p j)) x = @current_map_differential R m k U theta x v j.
Proof.
move=> [hClass [K [hK [hKU hOff]]]].
have hKN := continuous_compact
  (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m)) hK.
change (@compact XT ((fun x : X => x) @` K)) in hKN.
rewrite image_id in hKN.
pose C := @Build_smooth_compact_set R X NX GX U K hKU hKN.
pose P j := @field_coordinate_functional R k j.
have hP j : norm_bounded_linear NY NS (P j).
  exists 1; split; first exact: ler01.
  move=> y; change (`|y j| <= 1*NY y).
  by rewrite mul1r; exact: euclidean_coordinate_norm_bound.
have hChoose j : exists p : DT, forall x, U x -> tv p x = theta x j.
  have hScalar : norm_class_all_orders GX GS U (fun x => P j (theta x)).
    move=> q; exact: (@norm_class_postcompose_linear R X Y R^o NX NY NS GX GY GS U
      theta (P j) q (hP j) (hClass q)).
  have hZero x : ~ smooth_compact_carrier C x -> P j (theta x) = 0.
    by move=> hx; rewrite hOff // linear0.
  exact: (@smooth_test_represents_compact_function R X R^o NX NS GX GS U E ev hE C
    (fun x => P j (theta x)) hScalar hZero).
have [p hp] := choice hChoose.
exists p; split; first by move=> x j; exact: hp.
move=> x j v hx.
have hTheta := @current_map_differential_actual R m k U theta hClass x hx.
have ht := norm_differential_postcompose GX hTheta (hP j).
have hA := @norm_differential_domain_agreement R X R^o NX NS GX U
  (fun y => P j (theta y)) (tv (p j)) x _ (fun y hy => esym (hp j y hy)) ht.
rewrite elliptic_test_directional_gradient // (elliptic_scalar_gradient_correct hA) hom_compE.
reflexivity.
Qed.
End EllipticScalarTestValues.
