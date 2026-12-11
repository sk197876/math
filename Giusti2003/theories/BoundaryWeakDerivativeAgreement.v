(** Giusti (2003), section 8.5 and Theorem 10.3. Changing
    representatives on a null subset of an open patch preserves
    each signed weak derivative identity on that patch. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp functions
  classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm InnerMetric InnerNormTopologyAdapters RealNormUP NormMetric
  HilbertFormCompactness NormDifferentialUP Distributions SymmetricMultiIndices SymmetricMonomialTuples
  DistributionIteratedDerivative SmoothTestEvaluation
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral
  RestrictedIntegralIdentity MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality
  MeasureIntegralAlmostEquality MeasurableAlmostModification BorelRegularMeasureUP TopologicalBorel
  FiniteBorelProductRestriction MeasurableFunctionUP SummableRealFunctionUP PartialFunctionBasic
  RealMetricBackground AdmissibleDeformationRectifiableRestriction.
From GT2001 Require Import WeakDerivative.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryWeakDerivativeAgreement.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation T := (real_norm_metric_space GX).
Local Notation RT := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set T.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set E)).
Local Notation mu := (measure_restrict Leb (U : set E)).
Local Notation hm := (measure_restrict_is_measure hLeb (U : set E)).
Local Notation Loc f := (@locally_integrable R m U f).
Local Notation AE f g := (measure_almost_everywhere mu [set x : E | f x=g x]).
Local Notation I gamma g a := (is_measure_integral gamma (real_total_integrand g) a%:E).

Lemma giusti_10_3_local_integrability_almost_agreement (f g : X -> R) :
  Loc f -> AE f g -> Loc g.
Proof.
move=> [hf hF] hEq; split.
- apply: (@measurable_function_almost_equal R E RT mu hm _ _ hf).
  exact: (@measure_almost_equal_total R E RT mu
    (fun x : E => (f x : RT)) (fun x : E => (g x : RT))).2 hEq.
move=> K hK hKU.
have [b hb] := hF K hK hKU.
have hKE : closed (K : set E).
  exact: (@inner_norm_closedP R X _ hX K).2 (compact_closed (@metric_hausdorff R T) hK).
have hKM := @borel_regular_borel_measurable R E Leb hLeb (@euclidean_lebesgue_borel_regular R m) K (closed_borel_set hKE).
have hC := @measure_restrict_almost_everywhere R E mu hm (K : set E) _ hEq.
rewrite (@measure_restrict_nested_subset R E Leb U K hKU) in hC.
exists b.
apply: (@measure_integral_almost_equal R E (measure_restrict Leb K) (measure_restrict_is_measure hLeb K) _ _ _ hb).
apply: (@measure_almost_everywhere_mono R E (measure_restrict Leb K) (measure_restrict_is_measure hLeb K) _ _ _ hC)=> x hx.
exists ((g x)%:E); rewrite !real_total_integrand_graph.
by rewrite hx.
Qed.

Theorem giusti_10_3_weak_derivative_almost_agreement i (alpha : symmetric_indices m i)
    (u u' w w' : X -> R) :
  @has_weak_derivative R m U hU i alpha u w ->
  AE u u' -> AE w w' ->
  @has_weak_derivative R m U hU i alpha u' w'.
Proof.
move=> [hu hw hWeak] hUeq hWeq.
split.
- exact: giusti_10_3_local_integrability_almost_agreement hu hUeq.
- exact: giusti_10_3_local_integrability_almost_agreement hw hWeq.
move=> theta.
have [v [hv hv']] := hWeak theta.
have agree (f g phi : E -> R) t : AE f g ->
    is_measure_subset_integral Leb (U : set E) (real_total_integrand (fun x => f x*phi x)) t%:E ->
    is_measure_subset_integral Leb (U : set E) (real_total_integrand (fun x => g x*phi x)) t%:E.
  move=> hEq hQ.
  have hI := (@restricted_integral_zero_extension_iff R E Leb hLeb U _ _ hUM).2 hQ.
  apply: (@restricted_integral_zero_extension_iff R E Leb hLeb U _ _ hUM).1.
  apply: (@measure_integral_almost_equal R E mu hm _ _ _ hI).
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hEq)=> x hx.
  exists ((g x*phi x)%:E); rewrite !real_total_integrand_graph.
  by rewrite hx.
exists v; split.
- exact: (@agree u u' _ v hUeq hv).
exact: (@agree w w' _ ((-1)^+i*v) hWeq hv').
Qed.
End BoundaryWeakDerivativeAgreement.
