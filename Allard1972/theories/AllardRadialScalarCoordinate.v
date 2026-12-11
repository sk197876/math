(** Allard (1972), proof of 5.1(1), p. 445.
    The scalar radial test and its derivative are
    the values of the original distribution test
    and its coordinate derivative in dimension one. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness FiniteCoordinates EuclideanOneCoordinate EuclideanOneNormDifferential
  EuclideanScalarCurveEmbedding EuclideanDistributionMeasureContext
  RealMetricBackground RealNormUP NormMetric Hom NormOpenDomainLaws NormDifferentialUP
  NormRegularity NormRegularityLinearMaps NormDifferentialLinear ProductInnerDifferential
  NormHigherCurveDerivativeUP NormMetricScaleContinuity CompactSupportFunctionUP.
From Allard Require Import AllardRadialScalarRegularity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialScalarCoordinate.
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

Theorem allard_radial_scalar_coordinate (K : set XN) (f : E -> R^o) (L : E -> Hom E R^o) :
  compact K -> norm_class_all_orders hN hS setT f ->
  (forall x, ~ K x -> f x = 0) -> (forall x, has_norm_differential N NS setT f x (L x)) ->
  let theta t := f (e t) in
  let derivative t := L (e t) basis in
  [ /\ norm_class_all_orders hS hS setT theta, KC theta, KC derivative &
    forall t, has_norm_differential NS NS setT theta t (@scalar_coefficient_linear_map R R^o (derivative t)) ].
Proof.
move=> compact_K smooth_f off_K differential_f theta derivative.
have linear_e : linear (fun t : R^o => (e t : E)).
  by move=> c t u; apply/ffunP=> i; rewrite /euclidean_one_embed !ffunE.
pose A := @HomMap R R^o E (fun t => e t) (introT (asboolP _) linear_e).
have bounded_A : norm_bounded_linear NS N A.
  exists 1; split; first exact: ler01.
  by move=> t; change (N (e t) <= 1 * `|t|); rewrite euclidean_one_norm_coordinate /euclidean_one_embed ffunE mul1r.
have smooth_theta : norm_class_all_orders hS hS setT theta.
  move=> j; exact: (@norm_class_precompose_linear R R^o E R^o NS N NS hS hN hS
    setT f A j bounded_A (smooth_f j)).
have e_basis t : e t = t *: basis.
  apply/ffunP=> i; rewrite /euclidean_one_embed /coordinate_basis !ffunE (ord1 i) eqxx.
  by change (t = t * 1); rewrite mulr1.
have differential_theta t : has_norm_differential NS NS setT theta t
    (@scalar_coefficient_linear_map R R^o (derivative t)).
  have dA := @norm_differential_linear R R^o E NS N hS hN setT t A
    (norm_full_domain_interior NS t) bounded_A.
  have h := @norm_differential_compose_on R R^o E R^o NS N NS hS hN hS setT setT A f t A
    (L (e t)) (fun _ _ => Logic.I) dA (differential_f (e t)).
  have eq_map : hom_comp (L (e t)) A = @scalar_coefficient_linear_map R R^o (derivative t).
    apply: hom_ext=> u; rewrite hom_compE.
    change (hom_as_linear (L (e t)) (e u) = u *: L (e t) basis).
    by rewrite (e_basis u) linearZ.
  by rewrite eq_map in h.
have compact_KX : @compact X K.
  have h := continuous_compact (continuous_subspaceT (@euclidean_distribution_norm_to_inner R 1)) compact_K.
  change (@compact X ((fun x : XN => x) @` K)) in h.
  by rewrite image_id in h.
have compact_image : compact ((p : X -> S) @` K).
  apply: continuous_compact _ compact_KX.
  apply: continuous_subspaceT.
  apply: (@metric_fixed_lipschitz_continuous R X S p 1 ler01)=> u v.
  by rewrite -euclidean_one_scalar_isometry !euclidean_one_projectK mul1r.
have compact_theta : KC theta.
  split; first exact: allard_radial_scalar_class_zero_continuous (norm_class_continuous (smooth_theta 0%N)).
  apply: (real_function_compact_support_in_closed_set compact_image
    (compact_closed (@metric_hausdorff R S) compact_image)).
  move=> t outside; apply: off_K=> inside; apply: outside.
  by exists (e t); rewrite // euclidean_one_embedK.
have [compact_derivative _] := allard_radial_compact_scalar_bounds smooth_theta compact_theta differential_theta.
exact: (And4 smooth_theta compact_theta compact_derivative differential_theta).
Qed.

End RadialScalarCoordinate.
