(** Gilbarg and Trudinger (2001), sections 7.3 and 7.5, pp. 149 and 153.
    On a finite-measure domain, finite-exponent Sobolev fields
    satisfy the local integrability used in the weak derivative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  InnerMetric EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  HilbertFormCompactness RealNormUP NormMetric LocalUniquenessExample RealMetricBackground
  MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP MeasurablePostcomposition
  MeasurableGraphEquivalence BorelFunctionBasic PartialFunctionBasic
  TotalScalarLpUP TotalLoneSummability RestrictedTotalLone FiniteBorelProductRestriction
  SummableRealFunctionUP TopologicalBorel.
From GT2001 Require Import WeakDerivative SobolevLonePassage.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevLocalIntegrability.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation XT := (real_norm_metric_space GX).
Local Notation ST := (real_norm_metric_space GS).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Variable U : set XT.
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hMu := (measure_restrict_is_measure hLeb (U : set T)).

Lemma gt_7_22_lone_locally_integrable (f : X -> R) :
  total_scalar_lp mu 1 f -> @locally_integrable R n U f.
Proof.
move=> hF; split.
- pose j (x : ST) := (x : real_line_metric R).
  have hJ : continuous j := @scalar_norm_to_line_continuous R.
  have h := @measurable_function_borel_postcomposition R T
    [the topologicalType of ST] [the topologicalType of real_line_metric R]
    mu hMu (total_scalar_function f) j hF.2.1 (continuous_borel_function hJ).
  apply: (@measurable_function_graph_equivalent R T [the topologicalType of real_line_metric R]
    mu _ _ _ h)=> x z.
  split.
  - by move=> [a [ha <-]].
  by move=> hz; exists (f x).
move=> K hK hKU.
have hKM : measure_measurable Leb (K : set T).
  apply: euclidean_distribution_measure_borel.
  exact: closed_borel_set (compact_closed (@metric_hausdorff R XT) hK).
have hKMU := @measure_restrict_measurable R T Leb U K hKM.
have h := @total_lone_for_restricted_measure R T mu hMu K f hKMU hF.
have hr := @measure_restrict_nested_subset R T Leb U K hKU.
rewrite hr in h.
exact: (@total_lone_summable_real R T (measure_restrict Leb K)
  (measure_restrict_is_measure hLeb K) f h).
Qed.

Corollary gt_7_22_lp_locally_integrable (p mass : R) (f : X -> R) :
  1 < p -> 0 <= mass -> mu setT = mass%:E -> total_scalar_lp mu p%:E f ->
  @locally_integrable R n U f.
Proof.
move=> hp hm hMass hF.
exact: (gt_7_22_lone_locally_integrable
  (@gt_7_5_finite_mass_lone R T mu hMu p hp mass f hm hMass hF)).
Qed.
End SobolevLocalIntegrability.
