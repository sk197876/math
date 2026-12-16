(** OpenAI (2026), Lemma 7.1. Stationary rows for the localised projected measures *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import Bilinear Hom RealNormUP NormDifferentialUP NormHigherCurveDerivativeUP
  NormDifferentialLinear NormDifferentialLocal NormDifferentialDirectional
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialArithmetic
  ContinuousMultilinearUP ContinuousMultilinearSealed ScalarUnitCutoffUP
  ScalarUnitCutoffSealed ScalarUnitCutoffSmooth ScalarClassZeroMeasurable
  RealCurveDerivativeUP RealCurveDerivativeLaws RealCurvePolynomialDerivatives
  RealCurveDerivativeAlgebra RealMetricBackground NormMetric NormMetricScaleContinuity
  RealOpenIntervals NormDifferentialLocalMaximum ScalarCoefficients.
From Allard Require Import AllardRadialScalarRegularity AllardSliceProfile.
From OpenAI2026aer Require Import InwardCalculus.

From Federer Require Import TensorUP ProductInnerDifferential NormBilinearDifferentialAlgebra Hom InnerMetric InnerNorm InnerNormInequalities
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws NormDifferentialBilinearProduct
  NormDifferentialSubtraction NormDifferentialFiniteCalculus
  NormRegularityBilinear NormBoundedBilinearUP NormDifferentialScalarProduct
  NormDifferentialLocal
  NormBoundedLinearTopology MetricClosedBalls CoveringFamilyUP EuclideanClosedBallCompact.
From OpenAI2026aer Require Import MeanCutoff MeanPrimitive RadiusSquare.
From Federer Require Import InnerNormTopologyAdapters.

From Federer Require Import MetricSubsetBackground FiniteCoordinates HomInner
  HomInnerCoordinates SmoothCompactSet EuclideanClosedSupportTubeNorm NormRegularityBilinear
  MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralUniqueness MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP SummableRealArithmetic SummableIncreasingLimits LatticeL1ApproximationLaws.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardOrthogonalProjectors AllardFirstVariation AllardFirstVariationScalarProduct
  AllardLocalVarifolds AllardLocalFirstVariation AllardRadialTranslation
  AllardLocalVarifoldSimilarity AllardCompactnessStatement.
From MK2 Require Import HeightClassOneStationarity.
From OpenAI2026aer Require Import StationaryTests WeightedStationarity ProjectionMass MassLinear.
From Federer Require Import MeasureIntegralAlmostEquality MeasureRestriction RestrictedIntegralIdentity
  MeasureSubsetIntegral MeasureSupportUP MeasureSupport MeasureSupportLaws RadonSupport
  NormRegularityLocal NormClassOneRestriction NormLinearDomainLaws NormOpenDomainLaws.
From Allard Require Import AllardRadialSmoothLocalisation.

From OpenAI2026aer Require Import FitStationaryCut.
From Federer Require Import NormFiniteLinearBound.
From OpenAI2026aer Require Import FitStationaryScalar.
From OpenAI2026aer Require Import FitStationaryCoordinates.
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitPhase FitPhaseRemainder FitLaplacian FitIncrement FitDirectional.
From Federer Require Import FiniteCoordinates ComplexScalarCoordinateBounds Hom NormDifferentialUP
  NormDifferentialLocal NormClassOneUP NormRegularity NormPartialDerivative
  CoordinateClassSuccessor.
From Federer Require Import EuclideanInnerProduct InnerNorm EuclideanCoordinateMetric.
From Federer Require Import GrassmannAbbreviations.
From OpenAI2026aer Require Import FitSmooth FitEvaluation FitLeibniz.
From OpenAI2026aer Require Import FitScalarMode FitMeasure FitStationaryBase.
From OpenAI2026aer Require Import FitStationaryComplex FitMonomial FitModulationDerivative
  FitAction FitIntegratedSeries FitWeakDivergence FitEqual.
From OpenAI2026aer Require Import FitStationaryFlux FitWeightLocal.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitStationaryWeight.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation coef := (@scalar_coefficient_linear_map R R^o).
Local Notation D := (@has_real_curve_derivative R).
Variable n : nat.
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation Id := (hom_of_linear (linear_id E)).
Local Notation H := (Hom E R^o).
Variable m : nat.
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation T := (fun z : L => (set_val (inc z).2 : Hom E E)).
Variable V : set L -> \bar R.
Local Notation var0 := (@allard_local_total_first_variation R n m U V U = 0%E).
Variable W : set X.
Variables (G K : set X).
Local Notation cut := (pos @^-1` G).
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation field := (@is_norm_class_one_field R E E N N).
Hypotheses (ou : open U) (var : allard_local_varifold V) (stationary : var0)
  (ow : open W) (wg : W `<=` G) (gu : G `<=` U)
  (mg : measure_measurable V cut) (ck : compact K) (kw : K `<=` W).
Local Notation scalar := (@norm_class R E R^o N abs GN GA W).
Local Notation ds := (@has_norm_differential R E R^o N abs W).
Local Notation vanish f F := (forall x, measure_support mu x -> G x ->
  ~ K x -> f x = 0 /\ F x = 0).
Local Notation rhs f := (is_measure_integral (measure_restrict V cut)
  (real_total_integrand f) 0%E).
Local Notation Y := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation NO := (inner_norm ip).
Local Notation gE := (inner_norm_real_norm ip).
Local Notation Q := (Hom Y R^o).
Variables (p : Hom E Y) (a : E) (y : Y) (s : R).
Local Notation h x := (s^-1 *: (p (x-a)-y)).
Local Notation U1 := (@norm_class R Y R^o NO abs gE GA setT).
Local Notation du := (@has_norm_differential R Y R^o NO abs setT).
Local Notation low u F := (forall x, measure_support mu x -> G x ->
  ~ K x -> u (h x) = 0 /\ F (h x) = 0).
Local Notation P z b := (p (T z b)).
Hypothesis sp : 0 < s.
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation ii := (ComplexScalars.ii R).
Local Notation law := (ComplexScalars.laws R).
Local Notation re := (@ComplexScalars.re R).
Local Notation im := (@ComplexScalars.im R).
Local Notation Z := (@aer_fit_function R m).
Local Notation dir := (@aer_fit_direction R m).
Local Notation norm := (@aer_fit_wiener R m).
Local Notation test := (@aer_fit_scalar_test R m).
Local Notation act := (@aer_fit_measure_action R L (measure_restrict V cut)).
Local Notation inner c := (forall x, measure_support mu x -> G x ->
  ~ K x -> Z c (h x) = 0 /\ forall t, dir c (h x) t = 0).
Local Notation Q0 := ((m+2)%:Z).
Local Notation w := (@aer_fit_weight R m).
Local Notation modulate := (@aer_fit_modulate R m).
Local Notation d := (@aer_fit_differentiate R m).
Local Notation integrated := (@aer_fit_integrated R m L act (fun x => h (pos x))).
Local Notation eqn := (@aer_fit_equal R m (-Q0-1)).
Local Notation div u := (fun k => \sum_(i<m) d i (u i) k).
Local Notation lA := (@aer_fit_measure_linear R L _ (measure_restrict_is_measure var.1 cut)).
Local Notation uniq := (@aer_fit_measure_unique R L (measure_restrict V cut)).
Variables (z : {ffun 'I_m -> int} -> C) (B0 : R).
Hypotheses (zc : norm (Q0+1+1) z B0)
  (off : forall x, measure_support mu x -> G x -> ~ K x ->
    Z z (h x) = 0 /\ forall i, Z (d i z) (h x) = 0).
Variable scale : C.
Variable weight : L -> C.
Hypothesis plateau : forall x, weight x != scale ->
  Z z (h (pos x)) = 0 /\ forall i, Z (d i z) (h (pos x)) = 0.


(** Source for [aer_fit_weighted_flux]: blueprint eq:ce:moment.
    The weight is constant on the region tested by the inner
    cutoff. No derivative of the weight appears. *)
Theorem aer_fit_weighted_flux b A :
  (forall i, integrated (fun x => weight x*emb (P x b i)) (A i)) ->
  eqn z (div A) (fun _ => 0).
Proof.
move=> ac.
have zero : integrated (fun x => weight x*0) (fun _ => 0).
  have same : (fun x => weight x*0) = (fun _ => 0) by apply: funext=> x; rewrite mulr0.
  rewrite same; exact (@aer_fit_integrated_zero R m L act (fun x => h (pos x)) lA).
apply: (@aer_fit_weighted_divergence R m L act (fun x => h (pos x)) lA uniq
  z B0 weight scale zc plateau (fun i x => emb (P x b i)) A (fun _ => 0)
  (fun _ => 0) ac zero)=> k.
have [bc nil] := @aer_fit_stationary_mode R n m U V G K p a y s z B0 zc off k.
have test0 := @aer_fit_complex_direction R n m U V W G K ou var stationary
  ow wg gu mg ck kw p a y s sp b _ _ bc nil.
move: test0; congr (act _ _); apply: funext=> x.
by rewrite /dir mul0r addr0.
Qed.

(** Source for [aer_fit_weighted_moment]: blueprint eq:ce:moment.
    Localise both the first moment and the right hand side by
    the same weight. *)
Theorem aer_fit_weighted_moment b (v : E -> R) (J : E -> H) A D :
  scalar v 1%N -> (forall x, W x -> ds v x (s^-1 *: J x)) ->
  (forall i, integrated (fun x => weight x*(emb (v (pos x))*emb (P x b i))) (A i)) ->
  integrated (fun x => weight x*emb (J (pos x) (T x b))) D ->
  eqn z (div A) D.
Proof.
move=> cv dv ac dc.
apply: (@aer_fit_weighted_divergence R m L act (fun x => h (pos x)) lA uniq
  z B0 weight scale zc plateau (fun i x => emb (v (pos x))*emb (P x b i)) A
  (fun x => emb (J (pos x) (T x b))) D ac dc)=> k.
have [bc nil] := @aer_fit_stationary_mode R n m U V G K p a y s z B0 zc off k.
have test0 := @aer_fit_complex_displacement R n m U V W G K ou var stationary
  ow wg gu mg ck kw p a y s sp b _ _ _ _ bc nil cv dv.
move: test0; congr (act _ _); apply: funext=> x.
rewrite /dir mulr_sumr; congr (_+_).
by apply: eq_bigr=> i _; rewrite mulrA.
Qed.
End FitStationaryWeight.
