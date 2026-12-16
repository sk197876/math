(** Simon (1983), Section 7, pp. 43 and 46. The trace of
    the differential of a compactly supported coordinate
    vector field is the sum of its coordinate derivatives. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm HilbertFormCompactness RealNormUP NormClassOneUP NormClassOneLinearPostcompose
  NormFiniteLinearBound FiniteCoordinates FiniteDualDimension EuclideanLinearMaps TraceDefinition
  SmoothCompactSet LipschitzUP EuclideanJacobianMeasurable HausdorffMeasure EuclideanLebesgueDimensions
  MeasureUP MeasureSubsetIntegral SummableRealFunctionUP PartialFunctionUP.
From Simon1983 Require Import ChartDivergenceFormula.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChartVectorDivergenceIntegral.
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
Local Notation b := (@coordinate_basisP R m).
Local Notation tr := (@trace_Hom R (euclidean_two_nonzero R) E _ (@coordinate_basis R m) b).
Variables (f : X -> Y) (A : set X) (J : X -> R).
Variable K : smooth_compact_set hN setT.
Variables (u : E -> E) (D : E -> Hom E E).

Theorem simon_7_6_compact_chart_vector_divergence (g : Y -> R) :
  is_metric_lipschitz setT f -> measure_measurable L A ->
  (forall x y, A x -> A y -> f x = f y -> x = y) ->
  (forall x, A x -> partial_function_graph (extended_euclidean_jacobian f) x (J x)%:E) ->
  smooth_compact_carrier K `<=` A ->
  is_norm_class_one_field N N setT u D ->
  (forall x, ~ smooth_compact_carrier K x -> u x = 0) ->
  (forall x, A x -> tr (D x) = g (f x)*J x) ->
  is_measure_subset_integral H (f @` A) (real_total_integrand g) 0%E.
Proof.
move=> lipschitz measurable_A injective_f jacobian K_A smooth_u off_K weighted_trace.
pose coordinate i x := dual_basis b i (u x).
pose derivative i x := hom_comp (dual_basis b i) (D x).
apply: (@simon_7_6_compact_chart_tangent_integral R m n f A J K coordinate derivative g
  lipschitz measurable_A injective_f jacobian K_A).
- move=> i; apply: (@norm_class_one_linear_postcompose R E E R^o N N abs hN
    (@scalar_absolute_value_norm R) setT u D (dual_basis b i) smooth_u).
  exact: (@norm_finite_linear_bounded R E R^o N abs hN (@scalar_absolute_value_norm R) m _ b (dual_basis b i)).
- by move=> i x outside; rewrite /coordinate (off_K x outside) (lin0 (hom_linear (dual_basis b i))).
- move=> x Ax; rewrite /derivative -weighted_trace // trace_HomE.
  by apply: eq_bigr=> i _; rewrite hom_compE.
Qed.

End ChartVectorDivergenceIntegral.
