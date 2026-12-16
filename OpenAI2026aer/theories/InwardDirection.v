(** OpenAI (2026), Lemma 8.1. Differentiation along the rays of a chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval lra ring realfun normedtype.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  NormRegularityLocal ProductInnerDifferential NormBoundedLinearTopology
  InnerMetric InnerNorm InnerCauchy InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound
  HomSpaceTopology NormClassZeroWhole EuclideanDistributionMeasureContext NormPowerScalar
  NormClassOneDirectionalField CoordinateClassSuccessor NormPartialDerivative
  RealMetricBackground RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives.
From OpenAI2026aer Require Import BundleCut.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardDirection.
Variables (R : realType) (m : nat).
Local Notation V := (R_n R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation line := (real_line_metric R).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation H := (Hom V R^o).
Local Notation D := (@has_real_curve_derivative R).
Local Notation e := (@coordinate_basis R m).


(** Source for [aer_inward_continuous]: blueprint in:collar,
    eq:in:radialfield. Use the same scalar topology for
    differentiability and for integration over a closed interval. *)
Lemma aer_inward_continuous (f : X -> line) :
  continuous f -> norm_class_zero N abs setT f.
Proof.
move=> cf.
apply: (@norm_continuous_whole_class_zero R V R^o N abs GN GA f)=> x.
exact (continuous_comp (continuous_comp (@euclidean_distribution_norm_to_inner R m x)
  (cf x)) (@real_scalar_norm_identity_continuous R (f x))).
Qed.

(** Source for [aer_inward_line]: blueprint eq:in:radialfield.
    Restrict the differential to a line through the point. *)
Lemma aer_inward_line (f : V -> R) (x v : V) (t : R) (L : H) :
  has_norm_differential N abs setT f (x+t*:v) L ->
  D (fun s => f (x+s*:v)) t (L v).
Proof.
move=> df eps ep.
have limit := norm_differential_directional_limit GN GA df v.
have [r [rp bound]] := limit eps ep.
exists r; split=> // h hh.
rewrite scalerDl addrA mulrC.
exact (bound h hh).
Qed.

(** Source for [aer_inward_direction_continuous]: blueprint
    eq:in:radialfield. Every fixed directional derivative is
    continuous in the base variable. *)
Lemma aer_inward_direction_continuous (f : V -> R) (L : V -> H) :
  is_norm_class_one_field N abs setT f L -> forall v,
  continuous (fun x : X => (L x v : line)).
Proof.
move=> df v x.
have cv := @norm_class_one_directional_continuous R V R^o N abs GN GA setT f L v df.
exact (@aer_scalar_continuous_at R m setT _ x cv I).
Qed.

(** Source for [aer_inward_directional_field]: blueprint eq:in:radialfield.
    After integration in the scale variable apply Federer's
    criterion for continuous partial derivatives. Uniqueness
    then gives the differential in every direction. *)
Theorem aer_inward_directional_field (f : X -> line) (p : V -> V -> R) :
  continuous f -> (forall v, continuous (fun x : X => (p x v : line))) ->
  (forall x v, D (fun t => f (x+t*:v)) 0 (p x v)) ->
  exists L : V -> H, is_norm_class_one_field N abs setT f L /\
    forall x v, L x v = p x v.
Proof.
move=> cf cp der.
have partial x i : has_norm_partial_derivative abs f x i (p x (e i)).
  move=> eps ep.
  have [r [rp bound]] := der x (e i) eps ep.
  exists r; split=> // h hh.
  by have := bound _ hh; rewrite add0r scale0r addr0 mulrC.
have cls := @norm_class_successor_coordinate_fields R m R^o abs GA f
  (fun i x => p x (e i)) 0 (aer_inward_continuous cf) partial
  (fun i => (@norm_class_zeroP R V R^o N abs GN GA setT _).2
    (aer_inward_continuous (cp (e i)))).
have [L dl] := (@norm_class_firstP R V R^o N abs GN GA setT f).1 cls.
exists L; split=> // x v.
have dx : has_norm_differential N abs setT f (x+0*:v) (L x).
  by rewrite scale0r addr0; exact (norm_class_one_differential dl I).
exact (punctured_real_limit_unique (@aer_inward_line _ x v 0 (L x) dx) (der x v)).
Qed.
End InwardDirection.
