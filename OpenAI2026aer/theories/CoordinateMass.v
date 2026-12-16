(** OpenAI (2026), Corollary 7.5, blueprint ce:constancy.
    Recover the original measure by multiplication by the volume factor. *)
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

From Federer Require Import MeasureScaleIntegral LatticeL1ApproximationLaws
  CharacteristicFunctionUP CharacteristicFunctionSealed PartialZeroExtension
  MeasureSubsetIntegral InjectiveAreaMass EuclideanJacobianMeasurable HausdorffMeasure
  HausdorffClosedCoverAgreement EuclideanLebesgueCompactInner BorelFamilyBasic.
From OpenAI2026aer Require Import ChartIntegral.
From OpenAI2026aer Require Import CoordinateDensity CoordinateWeight CoordinateRadon.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section CoordinateMass.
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

(** Source for [aer_recover_volume]: blueprint ce:constancy,
    first display. The weighted measure is constant on B.
    Multiply by the volume factor on Z and use the area integral. *)
Lemma aer_recover_volume (B Z : set X) (c : R) (a : X -> line) (b : \bar R) :
  0 <= c -> borel_set Z -> Z `<=` B ->
  (forall X0, X0 `<=` B -> eta X0 = (c%:E * La X0)%E) ->
  (forall x, Z x -> {for x, continuous a}) ->
  (forall x, Z x -> a x * w x = 1) ->
  is_measure_subset_integral La Z (real_total_integrand a) b ->
  rho Z = (c%:E * b)%E.
Proof.
move=> c0 bz zb law ca inv integral.
pose h x := if pselect (Z x) then a x else 0.
have bh := @borel_continuous_region_extension X line Z a 0 bz ca.
have mh := aer_borel_real_integrand mr rad bh.
have mw := aer_borel_real_integrand mr rad bw.
have pos := real_total_nonnegative_almost mr w0.
have me := measure_with_density_is_measure mr pos.
have mz := borel_regular_borel_measurable mr (radon_borel_regular mr rad) bz.
have ez := measure_with_density_measurable mr pos mz.
have onZ x (zx : Z x) : h x = a x by rewrite /h; case: pselect.
have offZ x (zx : ~ Z x) : h x = 0 by rewrite /h; case: pselect.
have chi := @CharacteristicFunction.laws R X Z.
have same : (fun x => h x * w x) = @CharacteristicFunction.value R X Z.
  apply: funext=> x; case: (pselect (Z x))=> zx.
  - by rewrite (characteristic_on_set chi zx) (onZ _ zx) inv.
  by rewrite (characteristic_off_set chi zx) (offZ _ zx) mul0r.
have first : is_measure_integral eta (real_total_integrand h) (rho Z).
  apply: (@real_finite_density_integral_iff R X rho eta mr w h
    (measure_with_density_laws rho _) mw pos mh _).2.
  by rewrite same; exact: aer_characteristic_integral.
apply: (measure_integral_unique first).
apply: (@real_subset_integral_total R X eta Z a h _ onZ offZ).1.
apply: (@restricted_integral_zero_extension_iff R X eta me Z _ _ ez).1.
case: (eqVneq c 0)=> [eqn|ne].
- rewrite eqn mul0e.
  have zero : measure_restrict eta Z setT = 0%E.
    by rewrite /measure_restrict setIT (law _ zb) eqn mul0e.
  have em := measure_restrict_is_measure me Z.
  apply: (measure_integral_almost_equal em (real_total_zero_integral em)).
  exact: (measure_null_subset em (subsetT _) zero).
have cp : 0 < c by rewrite lt_neqAle eq_sym ne c0.
have ml := euclidean_lebesgue_is_measure R m.
have lz := borel_regular_borel_measurable ml (euclidean_lebesgue_borel_regular R m) bz.
have rep : measure_restrict eta Z = measure_scale c (measure_restrict La Z).
  apply: funext=> X0; apply: law; exact: subset_trans (@subIsetl X Z X0) zb.
rewrite rep.
apply: (@measure_scale_integral R X _ (measure_restrict_is_measure ml Z) c cp).
exact: (@restricted_integral_zero_extension_iff R X La ml Z _ b lz).2 integral.
Qed.
End CoordinateMass.
Section CoordinateArea.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R m).
Local Notation V := (R_n R n).
Local Notation H := (Hom E V).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hA).
Local Notation GN := (inner_norm_real_norm hA).
Local Notation ON := (@euclidean_operator_norm R m n).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation J := (@euclidean_linear_jacobian R m n m).
Local Notation NV := (inner_norm hB).
Local Notation GV := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hA).
Local Notation Y := (inner_metric_space hB).
Local Notation OI := (@euclidean_operator_norm R n m).
Local Notation GI := (@euclidean_operator_norm_is_norm R n m).
Local Notation op d s := (continuous_operator_norm_laws
  (@euclidean_hom_operator_space R d s)).
Variables (S W : set Y) (A : set X) (phi : V -> E) (psi : E -> V).
Hypothesis chart : is_norm_coordinate_system GV GN S W A phi psi 2%N.
Variables (C : V -> Hom V E) (M : E -> H).
Hypotheses (cc : norm_class GV GI W C 1%N) (cm : norm_class GN GO A M 1%N)
  (dc : forall y, W y -> has_norm_differential NV N W phi y (C y))
  (dm : forall x, A x -> has_norm_differential N NV A psi x (M x)).
Local Notation tr := (@trace_Hom R (euclidean_two_nonzero R) E _
  (@coordinate_basis R m) (@coordinate_basisP R m)).
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).

Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation a := (fun x => J (M x)).
Local Notation AX := (real_norm_metric_space GN).
Local Notation AY := (real_norm_metric_space GV).
Local Notation gradient := (@elliptic_scalar_gradient R m setT).
Local Notation line := (real_line_metric R).
Local Notation Ha := (@hausdorff_measure R Y m).
Local Notation La := (@euclidean_lebesgue_measure R m).
Variable P : set X.
Hypotheses (cp : compact P) (pa : P `<=` A).

(** Source for [aer_chart_subset_area]: blueprint ce:constancy,
    first paragraph. Apply Federer (1969), 3.2.3(1), pp. 243–244,
    on a Borel subset of P. The parametrisation is injective there. *)
Theorem aer_chart_subset_area (Z : set X) :
  borel_set Z -> Z `<=` P ->
  is_measure_subset_integral La Z (real_total_integrand a) (Ha (psi @` Z)).
Proof.
move=> bz zp.
have classp := norm_class_lower (leqnSn 1) (norm_coordinate_class_backward chart).
have [F [lip agree jac]] := @aer_chart_lipschitz_representative R m n A P psi M classp dm cp pa.
have mz := borel_regular_borel_measurable (euclidean_lebesgue_is_measure R m)
  (euclidean_lebesgue_borel_regular R m) bz.
have same : psi @` Z = F @` Z.
  apply/seteqP; split=> _ [x zx <-]; exists x=> //; by rewrite (agree x (zp _ zx)).
have inj : {in Z &, injective F}.
  move=> x y zx zy; have px := zp _ (set_mem zx); have py := zp _ (set_mem zy).
  rewrite (agree _ px) (agree _ py)=> eqn.
  by rewrite -(norm_coordinate_cancel chart (@pa _ px))
    -(norm_coordinate_cancel chart (@pa _ py)) eqn.
rewrite same.
have area := euclidean_injective_area_mass lip mz inj.
apply: (measure_integral_graph_equivalent _ area)=> x t.
case: (pselect (Z x))=> zx; last by rewrite !partial_function_zero_extension_off.
rewrite !partial_function_zero_extension_on // real_total_integrand_graph.
split=> eqn; first exact: (partial_function_single_valued (jac _ (zp _ zx)) eqn).
by rewrite -eqn; exact: jac _ (zp _ zx).
Qed.
End CoordinateArea.
