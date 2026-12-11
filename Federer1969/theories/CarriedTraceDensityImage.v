(** Federer (1969), 4.1.28, p. 386:
    restore the ambient mass-density identity from
    its original U representation. Use the
    exact image-integral law of 2.4.18,
    p. 90, then Borel hulls from
    2.2.3, p. 61, to retain every
    target set. The Borel regularity of
    the actual current variation is proved
    separately from its original compact support. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition PartialFunctionExtensionality
  PartialZeroExtension MeasureUP MeasureBasic MeasureSplit MeasureAlmostUP MeasureAlmostBasic
  MeasurePushforward MeasureDensity MeasureIntegralUP MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence MeasureSubsetIntegral SummableRealFunctionUP
  SummableDensityMass OpenSubspaceMeasure SubspaceBorelRegularMeasure
  InjectivePushforwardIntegral InjectiveSubsetIntegralTransport CovariantMeasureImage
  BorelRegularMeasureUP TopologicalBorel BorelMeasureAgreement
  CountablyMeasurableUP CountablyMeasurableBasic CountablyFiniteDensityBorel
  ExtendedRealOrderTopology PartialExtendedOrderLoci.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section TraceDensityImage.
Variable R : realType.
Variable X : pseudoMetricType R.
Variable U : set X.
Variable gamma : set X -> \bar R.
Hypothesis hGamma : is_measure gamma.
Hypothesis hRegular : is_borel_regular_measure gamma.
Hypothesis hFinite : (gamma setT < +oo)%E.
Local Notation UT := (set_type U).
Local Notation tau := (@open_subspace_measure R X U gamma).
Hypothesis hPush : measure_pushforward (@set_val X U) tau = gamma.
Variable k : X -> R.
Hypothesis hNonnegative : forall x, 0 <= k x.
Hypothesis hSummable : is_measure_summable gamma (real_total_integrand k).
Local Notation h := (real_total_integrand k).
Local Notation hU := (real_total_integrand (fun x : UT => k (set_val x))).
Local Notation beta := (measure_with_density tau hU).
Local Notation lambda := (measure_with_density gamma h).

(** Source for [carried_trace_density_image]: the
    exact ambient variation formula in 4.1.28,
    p. 386, uses the same original
    weighted measure on every target set.
    The actual current supplies the image's
    Borel regularity; no arbitrary nonmeasurable
    target is replaced by its trace value
    without the preceding Borel-hull argument. *)
Theorem carried_trace_density_image :
  is_borel_regular_measure (measure_pushforward (@set_val X U) beta) ->
  measure_pushforward (@set_val X U) beta = lambda.
Proof.
move=> hImageRegular.
have hTau : is_measure tau := @subspace_image_measure_laws R X U gamma hGamma.
have [b hIntegral] := hSummable.
have hPositive : measure_almost_everywhere gamma (partial_extended_nonnegative_locus h).
  apply: (@measure_almost_everywhere_mono R X gamma hGamma _ _ _
    (measure_almost_everywhere_true hGamma)) => x _.
  exists (k x)%:E; split; first by rewrite real_total_integrand_graph.
  rewrite lee_fin; exact: hNonnegative.
have hPositiveU : measure_almost_everywhere tau (partial_extended_nonnegative_locus hU).
  apply: (@measure_almost_everywhere_mono R UT tau hTau _ _ _
    (measure_almost_everywhere_true hTau)) => x _.
  exists (k (set_val x))%:E; split; first by rewrite real_total_integrand_graph.
  rewrite lee_fin; exact: hNonnegative.
have hBeta : is_measure beta := measure_with_density_is_measure hTau hPositiveU.
have hLambda : is_measure lambda := measure_with_density_is_measure hGamma hPositive.
have hCount : measure_countably_measurable gamma setT :=
  finite_measurable_set_countably_measurable (measure_measurable_whole hGamma) hFinite.
have hLambdaRegular : is_borel_regular_measure lambda :=
  @countably_finite_density_borel_regular R X gamma lambda h hGamma hRegular
    hCount (measure_with_density_laws gamma h) hIntegral.1 hPositive.
have hInclusion : injective (@set_val X U) by move=> a y hEq; exact: val_inj hEq.
have hCompose : partial_function_precompose (@set_val X U) h = hU.
  apply: partial_function_graph_extensionality => x a.
  exact: (@precompose_total_integrand_graph R UT X (@set_val X U) k x a).
have hSummableU : is_measure_summable tau hU.
  have hImage : is_measure_integral (measure_pushforward (@set_val X U) tau) h b%:E.
    by rewrite hPush.
  have hPull := (@injective_pushforward_integral_iff R UT X tau hTau
    (@set_val X U) h hInclusion b%:E).2 hImage.
  exists b; by rewrite hCompose in hPull.
apply: (@borel_regular_measures_agree R X _ lambda
  (@measure_pushforward_is_measure R UT X (@set_val X U) beta hBeta)
  hLambda hImageRegular hLambdaRegular)
  => A hA.
have hAMeasurable : measure_measurable gamma A :=
  borel_regular_borel_measurable hGamma hRegular hA.
have hPreMeasurable : measure_measurable tau ((@set_val X U) @^-1` A) :=
  @open_subspace_preimage_measurable R X U gamma A hAMeasurable.
have hTraceIntegral := summable_density_measurable_mass hTau hSummableU hPreMeasurable.
have hTracePre : is_measure_subset_integral tau ((@set_val X U) @^-1` A)
    (partial_function_precompose (@set_val X U) h) (beta ((@set_val X U) @^-1` A)).
  by rewrite hCompose.
have hAmbientIntegral := (@injective_image_subset_integral_iff R UT X tau gamma hTau
  (@set_val X U) A h _ hInclusion hPush).2 hTracePre.
have hLambdaIntegral := summable_density_measurable_mass hGamma hSummable hAMeasurable.
change (beta ((@set_val X U) @^-1` A) = lambda A).
exact: measure_integral_unique hAmbientIntegral hLambdaIntegral.
Qed.
End TraceDensityImage.
