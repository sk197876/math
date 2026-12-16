(** OpenAI (2026), Lemma 7.1. Stationarity of the horizontal mass variations *)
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
From OpenAI2026aer Require Import FitStationaryBase FitRowTests FitMassTests FitMassProfile.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitMassStationarity.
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
Variables (f : Y -> R) (F : Y -> Q) (b : 'I_m -> E).
Local Notation J := (@aer_fit_mass_test R m f F).
Hypothesis test : @aer_fit_mass_profile R m 74 f F.
Hypothesis gap : forall x, measure_support mu x -> G x -> ~ K x -> 148 < NO (h x).


(** Source for [aer_fit_mass_stationarity]: blueprint ce:fit.
    Each column is a constant ambient direction. Scaling
    the horizontal coordinate by a reciprocal radius in
    the interval from one half to one keeps every test
    in the interior patch. *)
Theorem aer_fit_mass_stationarity t :
  1/2 <= t <= 1 ->
  rhs (fun z => \sum_(i<m) J i (t *: h (pos z)) (P z (b i))).
Proof.
move=> /andP[lo hi].
have tp : 0 < t by lra.
pose r := s/t.
have rp : 0 < r by rewrite /r divr_gt0.
have same x : t *: h x = r^-1 *: (p (x-a)-y)
  by rewrite /r invfM invrK scalerA mulrC.
have cf : U1 f 1%N.
  by apply/(@norm_class_firstP R Y R^o NO abs gE GA setT f); exists F;
    exact (aer_fit_mass_class test).
have df x := @norm_class_one_differential R Y R^o NO abs setT f F
  (aer_fit_mass_class test) x I.
apply: (@aer_fit_zero_sum R n m U V G var [the finType of 'I_m]
  (fun i z => J i (t *: h (pos z)) (P z (b i))))=> i.
have [cg dg] := @aer_fit_mass_test_class R m f F i cf df.
have off x (sx : measure_support mu x) (gx : G x) (xk : ~ K x) :
    f (r^-1 *: (p (x-a)-y))*(r^-1 *: (p (x-a)-y)) i = 0 /\
    J i (r^-1 *: (p (x-a)-y)) = 0.
  rewrite -same.
  have far : 74 < NO (t *: h x).
    rewrite inner_normZ (ger0_norm (ltW tp)).
    have gt := @gap x sx gx xk.
    have pos := inner_norm_nonnegative ip (h x).
    apply: lt_le_trans _ (ler_wpM2r pos lo); lra.
  have [nil zero] := @aer_fit_mass_support R m 74 f F test _ far.
  exact (@aer_fit_mass_test_off R m f F i _ nil zero).
have main := @aer_fit_base_direction R n m U V W G K ou var stationary
  ow wg gu mg ck kw p a y r rp (b i) _ _ cg dg off.
have eqn : (fun z : L => J i (t *: h (pos z)) (P z (b i))) =
    (fun z : L => J i (r^-1 *: (p (pos z-a)-y)) (P z (b i)))
  by apply: funext=> z; rewrite same.
by rewrite eqn; exact main.
Qed.
End FitMassStationarity.
