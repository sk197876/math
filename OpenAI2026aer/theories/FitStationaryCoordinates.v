(** OpenAI (2026), Lemma 7.1. Testing in the translated and rescaled base coordinates *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitStationaryCoordinates.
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
Local Notation Y := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation NO := (inner_norm ip).
Local Notation gE := (inner_norm_real_norm ip).
Local Notation Q := (Hom Y R^o).
Variables (p : Hom E Y) (a : E) (y : Y) (s : R).
Variable W : set X.
Hypothesis ow : open W.
Local Notation h x := (s^-1 *: (p (x-a)-y)).
Local Notation U1 := (@norm_class R Y R^o NO abs gE GA setT).
Local Notation du := (@has_norm_differential R Y R^o NO abs setT).
Local Notation V1 := (@norm_class R E R^o N abs GN GA W).
Local Notation dv := (@has_norm_differential R E R^o N abs W).


(** Source for [aer_fit_coordinates_class]: blueprint eq:ce:moment.
    The rescaled horizontal projection is affine on the entire
    fitting domain. *)
Lemma aer_fit_coordinates_class :
  norm_class GN gE W (fun x => h x) 1%N /\
  forall x, W x -> has_norm_differential N NO W (fun z => h z) x (s^-1 *: p).
Proof.
have inside x (wx : W x) := (norm_domain_interior_neighbourhood GN W x).2
  (open_nbhs_nbhs (conj ((inner_norm_openP hB W).1 ow) wx)).
have bp := @norm_finite_linear_bounded R E Y N NO GN gE n _ (@coordinate_basisP R n) p.
pose b := -(p a+y).
have eqn : (fun x => h x) = (fun x => s^-1 *: (p x+b)).
  by apply: funext=> x; rewrite (linB (hom_linear _)) /b opprD addrA.
rewrite eqn; split.
- exact (norm_class_scale s^-1 (norm_class_add (norm_class_linear GN gE 1 inside bp)
    (norm_class_constant GN gE b 1 inside))).
move=> x wx.
have dp := norm_differential_linear GN gE (inside x wx) bp.
have db := norm_differential_constant GN gE b (inside x wx).
have der := norm_differential_add gE dp db.
rewrite addr0 in der; exact (norm_differential_scale GN gE s^-1 der).
Qed.

(** Source for [aer_fit_coordinates_test]: blueprint eq:ce:moment.
    Multiplication by the length scale cancels the scale factor
    in the differential. *)
Theorem aer_fit_coordinates_test (u : Y -> R) (F : Y -> Q) :
  0 < s -> U1 u 1%N -> (forall x, du u x (F x)) ->
  V1 (fun x => s*u (h x)) 1%N /\
  forall x, W x -> dv (fun z => s*u (h z)) x (hom_comp (F (h x)) p).
Proof.
move=> sp cu d.
have [ch dh] := aer_fit_coordinates_class.
have into x (_ : W x) : setT (h x) by [].
split.
- exact (norm_class_scale s (@norm_class_compose_on R E Y R^o N NO abs GN gE GA W setT
    (fun z => h z) u 1 into ch cu)).
move=> x wx.
have deriv := @norm_differential_compose_on R E Y R^o N NO abs GN gE GA W setT
  (fun z => h z) u x _ _ into (dh x wx) (d (h x)).
have same : s *: hom_comp (F (h x)) (s^-1 *: p) = hom_comp (F (h x)) p.
  apply: hom_ext=> v.
  by rewrite (linZ (hom_eval_linear _)) !hom_compE (linZ (hom_eval_linear _))
    (linZ (hom_linear _)) scalerA mulfV ?lt0r_neq0 // scale1r.
rewrite -same; exact (norm_differential_scale GN GA s deriv).
Qed.
End FitStationaryCoordinates.
