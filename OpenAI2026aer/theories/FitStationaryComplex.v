(** OpenAI (2026), Lemma 7.1. Complex variations on the base of the fitting cylinder *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitStationaryComplex.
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


(** Source for [aer_fit_zero_action]: blueprint eq:ce:moment.
    Testing with one and with the negative imaginary unit
    recovers both coordinates of the integral. *)
Lemma aer_fit_zero_action (g : L -> C) :
  (forall z, rhs (fun x => re (z*g x))) -> act g 0.
Proof.
move=> test0; split.
- have same : (fun x => re (1*g x)) = (fun x => re (g x))
    by apply: funext=> x; rewrite mul1r.
  rewrite re_zero -same; exact (test0 1).
have same : (fun x => re (-ii*g x)) = (fun x => im (g x))
  by apply: funext=> x; rewrite mulNr re_neg re_i_mul opprK.
rewrite im_zero -same; exact (test0 (-ii)).
Qed.

(** Source for [aer_fit_complex_test]: blueprint eq:ce:moment.
    The support restriction is inherited by every scalar part
    of the variation. *)
Lemma aer_fit_complex_test c A z :
  norm 3 c A -> inner c -> exists F : Y -> Q,
  [ /\ U1 (test z c) 1%N,
    forall x, du (test z c) x (F x), low (test z c) F &
    forall x t, F x t = re (z*dir c x t) ].
Proof.
move=> bound off.
have [F df] := aer_fit_scalar_differential z bound.
exists F; split.
- exact (aer_fit_scalar_class z bound).
- by move=> x; exact (df x).1.
- move=> x sx gx ox; have [v0 d0] := off x sx gx ox.
  split; first by rewrite /test v0 mulr0 re_zero.
  by apply: hom_ext=> t; rewrite (df _).2 d0 mulr0 re_zero (lin0 (hom_eval_linear _)).
by move=> x t; exact ((df x).2 t).
Qed.

(** Source for [aer_fit_complex_direction]: blueprint eq:ce:moment.
    A constant ambient direction gives the divergence equation
    for the projected tangent block. *)
Lemma aer_fit_complex_direction b c A :
  norm 3 c A -> inner c ->
  act (fun x => dir c (h (pos x)) (P x b)) 0.
Proof.
move=> ac off; apply: aer_fit_zero_action=> z.
have [F [cf df nil val]] := aer_fit_complex_test z ac off.
have main := @aer_fit_base_direction R n m U V W G K ou var stationary
  ow wg gu mg ck kw p a y s sp b _ _ cf df nil.
move: main; congr (is_measure_integral _ (real_total_integrand _) _).
by apply: funext=> x; rewrite val.
Qed.

(** Source for [aer_fit_complex_displacement]: blueprint eq:ce:moment.
    One factor of the displacement gives the flux equation
    for the first moment. *)
Theorem aer_fit_complex_displacement b c A (v : E -> R) (J : E -> H) :
  norm 3 c A -> inner c ->
  scalar v 1%N -> (forall x, W x -> ds v x (s^-1 *: J x)) ->
  act (fun x => emb (v (pos x))*dir c (h (pos x)) (P x b) +
    emb (J (pos x) (T x b))*Z c (h (pos x))) 0.
Proof.
move=> ac off cv dv; apply: aer_fit_zero_action=> z.
have [F [cf df nil val]] := aer_fit_complex_test z ac off.
have main := @aer_fit_base_displacement R n m U V W G K ou var stationary
  ow wg gu mg ck kw p a y s sp b _ _ _ _ cf df nil cv dv.
move: main; congr (is_measure_integral _ (real_total_integrand _) _).
apply: funext=> x; rewrite val /test mulrDr (complex_re_add law)
  [z*(emb _*_)]mulrCA [z*(emb _*_)]mulrCA !(complex_re_scale law).
by rewrite [re _*_]mulrC.
Qed.
End FitStationaryComplex.
