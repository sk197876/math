(** Gilbarg and Trudinger (2001), section 7.3, p. 149.
    A summable scalar field is determined on the open domain by
    its integrals against the smooth compact tests. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  EuclideanLebesgueDimensions HilbertFormCompactness RealNormUP NormMetric
  LocalUniquenessExample NormDifferentialUP Distributions PartialFunctionBasic
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureSubsetIntegral
  SummableRealFunctionUP SummableSubsetRestriction MeasurableFunctionUP
  MeasureIntegralGraphEquivalence NormedLebesguePoints MeasureLebesgueSet CenteredBallRelations
  PartialZeroExtension PartialZeroExtensionLaws PartialFunctionPostcomposition
  CurrentLipschitzLebesgueActionLebesguePoints
  SmoothingKernelSealed SmoothingDilationSealed SmoothingConvolutionUP
  SmoothingConvolutionExistence ScalarNormMetricCompleteness
  GloballySummableFieldLocalIntegrability.
From GT2001 Require Import WeakDensityPoints.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DensitySummable.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation XT := (real_norm_metric_space GX).
Local Notation ST := (real_norm_metric_space GS).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation phi := (@SmoothingKernel.value R n).
Local Notation psi := (@SmoothingDilation.value R n phi).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).

Theorem gt_7_3_summable_zero_density (f : X -> R^o) a :
  is_measure_measurable_function Leb (partial_function_total (f : XT -> ST)) ->
  is_measure_integral Leb (real_total_integrand (fun x : XT => `|f x|)) a%:E ->
  (forall theta : DT,
    is_measure_subset_integral Leb U (real_total_integrand (fun x => f x*tv theta x)) 0%:E) ->
  measure_almost_everywhere Leb [set x : XT | U x -> f x = 0].
Proof.
move=> hMeas hAbs hZero.
have hField := @globally_summable_field_locally_integrable R n R^o NS GS f a hMeas hAbs.
have hSep := @scalar_norm_separable R.
have hExists h : exists g : X -> R^o, 0 < h -> is_smoothing_convolution GS (psi h) f g.
  have [hh|hh] := pselect (0 < h).
  - have [g hg] := @smoothing_convolution_exists R n R^o NS GS
      (@scalar_norm_metric_complete R) hSep phi (@SmoothingKernel.laws R n)
      psi (@SmoothingDilation.laws R n phi) h hh f hField.
    by exists g.
  by exists (fun _ => 0); move=> hp; contradiction.
have [g hConv] := choice hExists.
set relation := @centered_closed_ball_relation R [the metricType R of XT].
have [C [hCC hCD]] := hSep.
have hPoints : measure_almost_everywhere Leb
    (@measure_lebesgue_set R [the metricType R of XT] [the metricType R of ST]
      Leb relation (partial_function_total (f : XT -> ST))).
  apply: (@federer_2_9_9 R [the metricType R of XT] R^o NS GS Leb relation
    (partial_function_total (f : XT -> ST)) C
    (@current_lipschitz_lebesgue_action_derivation_context R n) hMeas hCC hCD).
  move=> B _ hB.
  have hI : is_measure_summable Leb (real_total_integrand (fun x : XT => `|f x|)).
    by exists a.
  have [b hb] := @summable_measurable_zero_extension R XT Leb hLeb B _ hB hI.
  exists b.
  apply: (@measure_integral_graph_equivalent R XT Leb _ _ _ _ hb)=> x z.
  rewrite !partial_function_zero_extension_graph; split.
  - move=> [[hx hz]|hx]; last by right.
    left; split=> //; exists (f x); split=> //.
    exact: (real_total_integrand_graph _ _ _).1 hz.
  move=> [[hx [v [hv hz]]]|hx]; last by right.
  left; split=> //; change (f x=v) in hv.
  rewrite real_total_integrand_graph hv; exact: hz.
apply: (@measure_almost_everywhere_mono R XT Leb hLeb _ _ _ hPoints)=> x hp hx.
apply: (@gt_7_3_zero_action_at_lebesgue_point R n U hU f g hField hConv _ x hx hp).
by move=> theta; exact: hZero.
Qed.
End DensitySummable.
