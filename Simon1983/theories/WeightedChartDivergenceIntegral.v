(** Simon (1983), Section 7, pp. 43 and 46. Extend the
    weighted coordinate field by zero and integrate the
    trace of its differential over the base. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormMetric NormRegularity
  NormRegularityBilinear NormDifferentialUP NormDifferentialLocal NormDifferentialDirectional NormDifferentialScalarProduct
  NormClassOneUP FiniteCoordinates EuclideanLinearMaps TraceDefinition EuclideanJacobianMeasurable
  SmoothCompactSet LipschitzUP EuclideanLebesgueDimensions HausdorffMeasure
  MeasureUP MeasureSubsetIntegral SummableRealFunctionUP PartialFunctionUP.
From Simon1983 Require Import CompactChartFieldExtension ChartVectorDivergenceIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedChartDivergenceIntegral.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R m).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation X := (inner_metric_space IP).
Local Notation XN := (real_norm_metric_space hN).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation L := (@euclidean_lebesgue_measure R m).
Local Notation H := (@hausdorff_measure R Y m).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation tr := (@trace_Hom R (euclidean_two_nonzero R) E _
  (@coordinate_basis R m) (@coordinate_basisP R m)).
Variables (w : X -> Y) (A : set X) (J : X -> R) (u : E -> E).
Variables (DJ : E -> Hom E R^o) (Du : E -> Hom E E).
Variable K : smooth_compact_set hN setT.
Local Notation C := (smooth_compact_carrier K).

Theorem simon_7_6_weighted_chart_divergence_integral (g : Y -> R) :
  is_metric_lipschitz setT w -> measure_measurable L A ->
  (forall x y, A x -> A y -> w x = w y -> x = y) ->
  (forall x, A x -> partial_function_graph (extended_euclidean_jacobian w) x (J x)%:E) ->
  C `<=` A -> norm_class_all_orders hN hAbs A J -> norm_class_all_orders hN hN A u ->
  (forall x, A x -> ~ C x -> u x = 0) ->
  (forall x, A x -> has_norm_differential N abs A J x (DJ x)) ->
  (forall x, A x -> has_norm_differential N N A u x (Du x)) ->
  (forall x, A x -> tr (scalar_vector_product_linear_term (J x) (u x) (DJ x) (Du x)) =
    g (w x)*J x) ->
  is_measure_subset_integral H (w @` A) (real_total_integrand g) 0%E.
Proof.
move=> lipschitz measurable injective_chart jacobian C_A smooth_J smooth_u off_C diff_J diff_u trace.
pose field x := J x *: u x.
have smooth_field j : norm_class hN hN A field j.
  exact: (@norm_class_scalar_product R E E N N hN hN A J u j (smooth_J j) (smooth_u j)).
have closed_C : @closed XN C.
  exact: (compact_closed (@metric_hausdorff R XN) (smooth_compact_is_compact K)).
have zero_off_C x : A x -> ~ C x -> field x = 0.
  by move=> Ax outside; rewrite /field (off_C x Ax outside) scaler0.
have [v [smooth_v agrees off_support]] := @simon_7_2_compact_chart_field_extension R E E
  N N hN hN A C field closed_C C_A smooth_field zero_off_C.
have [Dv class_v] := (norm_class_firstP hN hN setT v).1 (smooth_v 1%N).
apply: (@simon_7_6_compact_chart_vector_divergence R m n w A J K v Dv g
  lipschitz measurable injective_chart jacobian C_A class_v off_support)=> x Ax.
have local_derivative := @norm_differential_scalar_product R E E N N hN hN A J u x
  (DJ x) (Du x) (diff_J x Ax) (diff_u x Ax).
have actual := @norm_differential_restrict R E E N N setT A v x (Dv x)
  (fun _ _ => I) (norm_differential_interior local_derivative)
  (norm_class_one_differential class_v Logic.I).
have same := @norm_differential_domain_agreement R E E N N hN A v field x (Dv x) agrees actual.
have d_eq := @norm_differential_unique R E E N N hN hN A field x (Dv x)
  (scalar_vector_product_linear_term (J x) (u x) (DJ x) (Du x)) same local_derivative.
by rewrite d_eq; exact: trace.
Qed.

End WeightedChartDivergenceIntegral.
