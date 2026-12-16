(** OpenAI (2026), Lemma 7.1. Horizontal tests and tests against a displacement *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitStationaryBase.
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


(** Source for [aer_fit_base_vanish]: blueprint eq:ce:moment.
    A base test vanishing to first order outside the compact
    inner set has the same property after lifting. *)
Lemma aer_fit_base_vanish (u : Y -> R) (F : Y -> Q) :
  low u F -> vanish (fun x => s*u (h x)) (fun x => hom_comp (F (h x)) p).
Proof.
move=> off x sx gx ox; have [u0 f0] := off x sx gx ox.
rewrite u0 f0 mulr0; split=> //.
by apply: hom_ext=> v; rewrite hom_compE !(lin0 (hom_eval_linear _)).
Qed.

(** Source for [aer_fit_base_direction]: blueprint eq:ce:moment.
    Test with a constant ambient vector times the base test. *)
Lemma aer_fit_base_direction (b : E) (u : Y -> R) (F : Y -> Q) :
  U1 u 1%N -> (forall x, du u x (F x)) -> low u F ->
  rhs (fun z => F (h (pos z)) (P z b)).
Proof.
move=> cu d off.
have [cg dg] := @aer_fit_coordinates_test R n m p a y s W ow u F sp cu d.
have main := @aer_fit_stationary_direction R n m U V W G K ou var stationary
  ow wg gu mg ck kw b _ _ cg dg (aer_fit_base_vanish off).
exact main.
Qed.

(** Source for [aer_fit_base_displacement]: blueprint eq:ce:moment.
    The displacement is measured in units of the length scale.
    Its differentiated contribution is independent of that scale. *)
Theorem aer_fit_base_displacement (b : E) (u : Y -> R) (F : Y -> Q)
    (v : E -> R) (J : E -> H) :
  U1 u 1%N -> (forall x, du u x (F x)) -> low u F ->
  scalar v 1%N -> (forall x, W x -> ds v x (s^-1 *: J x)) ->
  rhs (fun z => v (pos z)*F (h (pos z)) (P z b) +
    u (h (pos z))*J (pos z) (T z b)).
Proof.
move=> cu d off cv dv.
have [cg dg] := @aer_fit_coordinates_test R n m p a y s W ow u F sp cu d.
have main := @aer_fit_stationary_product R n m U V W G K ou var stationary
  ow wg gu mg ck kw b _ v _ _ cg dg (aer_fit_base_vanish off) cv dv.
move: main; congr (is_measure_integral _ (real_total_integrand _) _).
apply: funext=> z; rewrite hom_compE (linZ (hom_eval_linear _)).
congr (_ + _).
change (s*u (h (pos z))*(s^-1*J (pos z) (T z b)) =
  u (h (pos z))*J (pos z) (T z b)).
by rewrite !mulrA [s*_ *s^-1]mulrAC mulfV ?lt0r_neq0 // mul1r.
Qed.
End FitStationaryBase.
