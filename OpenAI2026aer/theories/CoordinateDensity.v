(** OpenAI (2026), Corollary 7.5, blueprint ce:constancy.
    Distributional constancy of the measure obtained by division
    by the volume factor. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialDirectional
  InnerNorm InnerMetric InnerProductUP InnerProductLaws HomInner
  HomInnerCoordinates AdjointUP Adjoint OrthonormalFamilies TraceDefinition TraceCyclic
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates EuclideanHomOperator EuclideanLinearJacobian EuclideanLinearMaps
  TangentConeUP ScalarNormalizationRegularity NormDifferentialArithmetic NormDifferentialLinear.
From Federer Require Import NormCoordinateSystemUP NormCoordinateTangent
  ContinuousOperatorUP NormOperatorNormUP NormRegularityBilinear.
From OpenAI2026aer Require Import OperatorCalculus ChartJacobian.

From Federer Require Import NormDifferentialScalarProduct NormDifferentialLocal
  ProductInnerDifferential TraceDefinition.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors AllardGrassmann AllardFiniteTangentProjector
  AllardFiniteMeanCurvature.
From Federer Require Import EuclideanSubmanifoldUP EllipticScalarGradient.
From OpenAI2026aer Require Import ShapeTrace.
From MK2 Require Import HeightCurvatureSecondForm.
From Simon1983 Require Import ChartTangentDifferential WeightedCoordinateDivergence.
From OpenAI2026aer Require Import ChartCoordinates ChartTrace.

From Federer Require Import NormMetric NormClassOneDirectionalField SmoothCompactSet
  NormClassZeroTopology InnerNormTopologyAdapters EuclideanClosedSupportTubeNorm
  NormBoundedLinearTopology MetricSubsetBackground RealMetricBackground
  EuclideanDistributionMeasureContext ScalarClassZeroMeasurable.
From OpenAI2026aer Require Import BundleCut.
From OpenAI2026aer Require Import CoordinateTest.

From Federer Require Import MeasureUP MeasureBasic MeasureRestriction MeasurePushforward
  MeasureNullModification MeasureIntegralUP MeasureIntegralAlmostEquality
  MeasureSupport MeasureAlmostUP MeasureAlmostBasic SummableRealFunctionUP
  PartialFunctionUP MeasureIntegralGraphEquivalence RestrictedIntegralIdentity
  RealSubsetIntegralGraph TopologicalBorel.
From Allard Require Import AllardVarifolds AllardLocalVarifolds AllardCompactnessStatement
  AllardLocalFirstVariation AllardLocalWeightRegularity AllardBesicovitchMeasures.
From OpenAI2026aer Require Import ContainedWeight RealIntegrals CoordinateGradient.

From Federer Require Import CompactFiniteMeasurePushforward StructureEuclideanFiniteRadon
  ClassOneCompactGlobalLipschitzRepresentative BorelContinuousRegion BorelFunctionUP BorelRegularMeasureUP
  RadonMeasureUP RadonBorelRegularity MeasureDensity MeasureDensityUP MeasureDensityNonnegativeTotal
  RealFiniteDensityIntegral RealTotalCharacteristicBounds CountablyFiniteDensityBorel
  StieltjesDaniellIntegral PartialFunctionBasic MeasurableFunctionUP
  FiniteNormEquivalence RadonProperPushforward.
From OpenAI2026aer Require Import WeightedImage.

From Federer Require Import CountablyMeasurableBasic DerivationIntegral
  BorelFunctionBasic BVCurveMeasurable MeasureIntegralUniqueness MeasureFiniteClosure
  RadonProperPushforward EuclideanLebesgueDimensions
  ScalarIntegralDistribution RadonMeasureUP.
From Allard Require Import AllardTangentialTestConstancy AllardTangentialMeasureConstancy
  AllardFlatCoordinatesMeasure.
From Federer Require Import CompactSupportFunctionUP MeasureSplit IsotropyGroupTopology.
From Allard Require Import AllardWeakTopology AllardFirstVariationFunctional.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section CoordinateDensity.
Variables (R : realType) (m : nat).
Local Notation E := (R_n R m).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hA).
Local Notation GN := (inner_norm_real_norm hA).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation X := (inner_metric_space hA).
Local Notation AX := (real_norm_metric_space GN).
Local Notation line := (real_line_metric R).
Local Notation gradient := (@elliptic_scalar_gradient R m setT).
Local Notation La := (@euclidean_lebesgue_measure R m).
Variable rho : set X -> \bar R.
Hypotheses (mr : is_measure rho) (rad : is_radon_measure rho).
Variable w : X -> line.
Hypotheses (bw : is_borel_function w) (w0 : forall x, 0 <= w x).
Local Notation eta := (measure_with_density rho (real_total_integrand w)).
Hypotheses (fr : (rho setT < +oo)%E)
  (bound : exists C0 : R, 0 <= C0 /\ forall x, `|w x| <= C0).

(** Source for [aer_bounded_density_radon]: blueprint
    ce:constancy, first paragraph. Finiteness of the original
    measure and boundedness of the density suffice. *)
Theorem aer_bounded_density_radon :
  [ /\ is_measure eta, is_borel_regular_measure eta,
    (eta setT < +oo)%E & is_radon_measure eta ].
Proof.
have pos := real_total_nonnegative_almost mr w0.
have mw := aer_borel_real_integrand mr rad bw.
have law := measure_with_density_laws rho (real_total_integrand w).
have me := measure_with_density_is_measure mr pos.
have br := radon_borel_regular mr rad.
have mt := measure_measurable_whole mr.
have count := finite_measurable_set_countably_measurable mt fr.
have be := countably_finite_density_borel_regular mr br count law mw pos.
have [C0 [c0 high]] := bound.
have [v vi] := @aer_bounded_supported R X rho mr w setT C0 mt fr c0
  (borel_map_measure_measurable mr br bw) (fun x _ => high x) (fun x out => False_ind _ (out I)).
have area := nonnegative_density_subset_integral mr mw pos mt.
have value := (@real_subset_integral_total R X rho setT w w (eta setT)
  (fun _ _ => erefl) (fun _ out => False_ind _ (out I))).1 area.
have finite : (eta setT < +oo)%E.
  by rewrite (measure_integral_unique value vi) ltry.
by split=> //; exact: (structure_euclidean_finite_borel_radon me be finite).
Qed.

(** Source for [aer_norm_radon]: blueprint ce:constancy.
    Transport a Radon measure between the two Euclidean topologies
    by the identity. Compare Allard (1972), proof of 4.6(3), p. 438. *)
Lemma aer_norm_radon : @is_radon_measure R AX rho.
Proof.
pose i := (fun x : X => (x : AX)).
have lc := @finite_norm_locally_compact R E m
  (@coordinate_basis R m) (@coordinate_basisP R m) N GN.
change (is_radon_measure (measure_pushforward i rho)).
apply: (@proper_continuous_radon_pushforward R X AX rho mr rad i
  (@metric_hausdorff R AX) lc (@euclidean_distribution_inner_to_norm R m)).
move=> K ck.
have image : i @^-1` K = (fun x : AX => (x : X)) @` K.
  by apply/seteqP; split=> x; [move=> hx; exists x | move=> [y hy <-]].
rewrite image.
exact: (continuous_compact (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m)) ck).
Qed.
End CoordinateDensity.
Section VolumeConstancy.
Variables (R : realType) (m : nat).
Local Notation E := (R_n R m).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hA).
Local Notation GN := (inner_norm_real_norm hA).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation X := (inner_metric_space hA).
Local Notation AX := (real_norm_metric_space GN).
Local Notation line := (real_line_metric R).
Local Notation gradient := (@elliptic_scalar_gradient R m setT).
Local Notation La := (@euclidean_lebesgue_measure R m).
Variable rho : set X -> \bar R.
Hypotheses (mr : is_measure rho) (rad : is_radon_measure rho).
Variable w : X -> line.
Hypotheses (bw : is_borel_function w) (w0 : forall x, 0 <= w x).
Local Notation eta := (measure_with_density rho (real_total_integrand w)).
Hypotheses (fr : (rho setT < +oo)%E)
  (bound : exists C0 : R, 0 <= C0 /\ forall x, `|w x| <= C0).

(** Source for [aer_coordinate_density_constant]: blueprint
    ce:constancy, first display and the following paragraph. Apply
    the distributional argument of Allard (1972), proof of 4.6(3),
    p. 438, and Federer (1969), 4.1.4, to the weighted measure. *)
Theorem aer_coordinate_density_constant (B : set AX) (z : E) :
  open B -> connected B -> B z ->
  (forall (K : set AX) (f : E -> R^o), compact K -> K `<=` B ->
    norm_class_all_orders GN GA setT f -> (forall x, ~ K x -> f x = 0) ->
    forall v, is_measure_integral rho
      (real_total_integrand (fun x => gradient f x v * w x)) 0%E) ->
  exists c : R, 0 <= c /\ forall Z, Z `<=` B -> eta Z = (c%:E * La Z)%E.
Proof.
move=> ob connectedB bz vanishes.
have [me _ _ re] := aer_bounded_density_radon mr rad bw w0 fr bound.
have radonE := @aer_norm_radon R m eta me re.
have radonL := @allard_flat_coordinate_lebesgue_radon R m.
have test (K : set AX) (f : E -> R^o) :
    compact K -> K `<=` B -> norm_class_all_orders GN GA setT f ->
    (forall x, ~ K x -> f x = 0) -> forall i : 'I_m, is_measure_integral eta
      (real_total_integrand (fun x => gradient f x (@coordinate_basis R m i))) 0%E.
  move=> ck kb cf off i; pose v := @coordinate_basis R m i.
  have [cont _ _] := @aer_coordinate_gradient R m K f ck cf off v.
  have mw := aer_borel_real_integrand mr rad bw.
  have mg := aer_borel_real_integrand mr rad (continuous_borel_function cont).
  apply: (@real_finite_density_integral_iff R X rho eta mr w (fun x => gradient f x v)
    (measure_with_density_laws rho _) mw (real_total_nonnegative_almost mr w0) mg _).2.
  exact (vanishes K f ck kb cf off v).
have [c law] := @allard_tangential_test_constancy R m eta B z me radonE ob connectedB bz test.
exists c.
apply: (@allard_constant_on_open_of_smooth_tests R m eta B c z me radonE radonL ob bz).
move=> f smooth compactf fb.
have value := law (real_function_support f) f (@radon_value R AX La f) compactf.2
  fb smooth (fun x out => real_function_zero_off_support out)
  (@radon_value_integral R AX La (@euclidean_lebesgue_is_measure R m) radonL f compactf).
exact: (@radon_valueP R AX eta f _ value).
Qed.
End VolumeConstancy.
