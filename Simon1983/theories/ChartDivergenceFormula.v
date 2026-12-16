(** Simon (1983), Section 7, pp. 43 and 46. The compactly
    supported tangent contribution vanishes after pulling back
    to an injective chart. The chart formula identifies the
    Jacobian-weighted divergence with an ordinary divergence. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm HilbertFormCompactness FiniteCoordinates RealNormUP NormClassOneUP NormDifferentialUP
  NormClassOneDirectionalField SmoothCompactSet LipschitzUP EuclideanJacobianMeasurable
  HausdorffMeasure EuclideanLebesgueDimensions MeasureUP MeasureSubsetIntegral
  MeasureIntegralUP RealSubsetIntegralGraph SummableRealFunctionUP PartialFunctionUP.
From Simon1983 Require Import ChartAreaPullback TangentialDivergenceIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChartDivergenceFormula.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R m).
Local Notation P := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space P).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation N := (inner_norm P).
Local Notation hN := (inner_norm_real_norm P).
Local Notation L := (@euclidean_lebesgue_measure R m).
Local Notation H := (@hausdorff_measure R Y m).
Local Notation abs := (fun t : R^o => `|t|).
Variables (f : X -> Y) (A : set X) (J : X -> R).
Variable K : smooth_compact_set hN setT.
Variables (u : 'I_m -> E -> R^o) (Du : 'I_m -> E -> Hom E R^o).
Local Notation div_u := (fun x : X => \sum_i Du i x (@coordinate_basis R m i)).

Theorem simon_7_6_compact_chart_tangent_integral (g : Y -> R) :
  is_metric_lipschitz setT f -> measure_measurable L A ->
  (forall x y, A x -> A y -> f x = f y -> x = y) ->
  (forall x, A x -> partial_function_graph (extended_euclidean_jacobian f) x (J x)%:E) ->
  smooth_compact_carrier K `<=` A ->
  (forall i, is_norm_class_one_field N abs setT (u i) (Du i)) ->
  (forall i x, ~ smooth_compact_carrier K x -> u i x = 0) ->
  (forall x, A x -> div_u x = g (f x)*J x) ->
  is_measure_subset_integral H (f @` A) (real_total_integrand g) 0%E.
Proof.
move=> lipschitz measurable_A injective_f jacobian K_A smooth_u off_K weighted_divergence.
apply: (@simon_7_1_chart_area_pullback R m n f A J g 0%E lipschitz measurable_A injective_f jacobian).2.
have zero := @simon_7_2_compact_coordinate_divergence R m K u Du smooth_u off_K.
have off_A x : ~ A x -> div_u x = 0.
  move=> outside; apply: big1=> i _.
  have differential z := @norm_class_one_differential R E R^o N abs setT (u i) (Du i)
    (smooth_u i) z I.
  have zero_D := @norm_differential_zero_off_compact R E R^o N abs hN (@scalar_absolute_value_norm R)
    K (u i) (Du i) (off_K i) differential x (fun Kx => outside (K_A x Kx)).
  by rewrite zero_D hom_zeroE.
exact: (@real_subset_integral_total R X L A (fun x => g (f x)*J x) div_u 0%E
  weighted_divergence off_A).2 zero.
Qed.
End ChartDivergenceFormula.
