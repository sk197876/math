(** OpenAI (2026), Lemma 7.1. The scaled displacement and its differential *)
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
From Federer Require Import NormRegularityLinearMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitGraphDisplacement.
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
Variable l : nat.
Local Notation Z := (R_n R l).
Local Notation ipz := (@euclidean_inner_productP R l).
Local Notation NZ := (inner_norm ipz).
Local Notation gz := (inner_norm_real_norm ipz).
Variables (q : Hom E Z) (b : Z) (f : Y -> Z) (F : Y -> Hom Y Z).


(** Source for [aer_fit_displacement]: blueprint eq:ce:moment.
    The vertical offset is fixed when the scale and centre are
    chosen. Both components use the same scale. *)
Definition aer_fit_displacement (x : E) := s^-1 *: (q (x-a)-b)-f (h x).
Local Notation v := aer_fit_displacement.

(** Source for [aer_fit_normal_row]: blueprint eq:ce:moment.
    Subtract the slope applied to the horizontal projection.
    This row kills every tangent vector of the graph. *)
Definition aer_fit_normal_row x := q-hom_comp (F (h x)) p.
Local Notation J := aer_fit_normal_row.

Hypothesis cf : norm_class gE gz setT f 1%N.
Hypothesis df : forall x, has_norm_differential NO NZ setT f x (F x).

(** Source for [aer_fit_displacement_class]: blueprint eq:ce:moment.
    Both rescaled coordinate maps are affine. *)
Lemma aer_fit_displacement_class : norm_class GN gz W v 1%N.
Proof.
have [ch _] := @aer_fit_coordinates_class R n m p a y s W ow.
have [cz _] := @aer_fit_coordinates_class R n l q a b s W ow.
exact (norm_class_subtract cz (@norm_class_compose_on R E Y Z N NO NZ GN gE gz
  W setT (fun x => h x) f 1 (fun _ _ => I) ch cf)).
Qed.

(** Source for [aer_fit_displacement_differential]: blueprint eq:ce:moment.
    The normal row carries exactly one reciprocal length. *)
Lemma aer_fit_displacement_differential x :
  W x -> has_norm_differential N NZ W v x (s^-1 *: J x).
Proof.
move=> wx.
have [_ dh] := @aer_fit_coordinates_class R n m p a y s W ow.
have [_ dz] := @aer_fit_coordinates_class R n l q a b s W ow.
have dg := @norm_differential_compose_on R E Y Z N NO NZ GN gE gz W setT
  (fun t => h t) f x _ _ (fun _ _ => I) (dh x wx) (df _).
have same : hom_comp (F (h x)) (s^-1 *: p) = s^-1 *: hom_comp (F (h x)) p.
  by apply: hom_ext=> w; rewrite (linZ (hom_eval_linear _)) !hom_compE
    (linZ (hom_eval_linear _)) (linZ (hom_linear _)).
rewrite same in dg.
rewrite /J scalerBr; exact (norm_differential_subtract GN gz (dz x wx) dg).
Qed.

(** Source for [aer_fit_row_linear]: blueprint eq:ce:moment.
    The coordinate of the displacement is a linear test
    on the range space. *)
Lemma aer_fit_row_linear i : linear (fun z : Z => (z i : R^o)).
Proof. by move=> r x t; rewrite !ffunE. Qed.

(** Source for [aer_fit_row]: blueprint eq:ce:moment.
    Use the same coordinate in the variation and the equation. *)
Definition aer_fit_row i : Hom Z R^o :=
  @HomMap R Z R^o (fun z => z i) (asboolT (aer_fit_row_linear i)).
Local Notation row := aer_fit_row.

(** Source for [aer_fit_displacement_coordinate]: blueprint eq:ce:moment.
    The scalar variation is the indicated component of the
    displacement. *)
Theorem aer_fit_displacement_coordinate i :
  V1 (fun x => v x i) 1%N /\
  forall x, W x -> dv (fun z => v z i) x (s^-1 *: hom_comp (row i) (J x)).
Proof.
have bi := @norm_finite_linear_bounded R Z R^o NZ abs gz GA l _ (@coordinate_basisP R l) (row i).
split.
- exact (@norm_class_postcompose_linear R E Z R^o N NZ abs GN gz GA W v
    (row i) 1 bi aer_fit_displacement_class).
move=> x wx.
have same : hom_comp (row i) (s^-1 *: J x) = s^-1 *: hom_comp (row i) (J x).
  by apply: hom_ext=> w; rewrite (linZ (hom_eval_linear _)) !hom_compE
    (linZ (hom_eval_linear _)) (linZ (hom_linear _)).
rewrite -same.
exact (@norm_differential_postcompose R E Z R^o N NZ abs GN W v x _ (row i)
  (aer_fit_displacement_differential wx) bi).
Qed.
End FitGraphDisplacement.
