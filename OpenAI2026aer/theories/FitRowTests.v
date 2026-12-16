(** OpenAI (2026), Lemma 7.1. Subtracting the horizontal slope in the energy test *)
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
From OpenAI2026aer Require Import FitStationaryBase.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitRowTests.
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
Variables (u : Y -> R) (F : Y -> Q) (v : E -> R) (J : E -> H).
Hypotheses (cu : U1 u 1%N) (df : forall x, du u x (F x)) (off : low u F)
  (cv : scalar v 1%N) (dv : forall x, W x -> ds v x (s^-1 *: J x)).


(** Source for [aer_fit_row_integrand]: blueprint eq:ce:moment.
    This is the derivative of the displacement times the cutoff
    in the projected ambient direction. *)
Definition aer_fit_row_integrand (z : L) (b : E) :=
  v (pos z)*F (h (pos z)) (P z b)+u (h (pos z))*J (pos z) (T z b).
Local Notation row := aer_fit_row_integrand.

(** Source for [aer_fit_row_horizontal]: blueprint eq:ce:moment.
    The extra factor is an entry of the graph differential.
    Differentiating it produces one of the Hessian terms. *)
Lemma aer_fit_row_horizontal b (g : Y -> R) (D : Y -> Q) :
  U1 g 1%N -> (forall x, du g x (D x)) ->
  rhs (fun z => g (h (pos z))*row z b +
    u (h (pos z))*v (pos z)*D (h (pos z)) (P z b)).
Proof.
move=> cg dg.
pose L0 x := scalar_vector_product_linear_term (u x) (g x : R^o) (F x) (D x).
have d x : du (fun y => u y*g y) x (L0 x).
  exact: (norm_differential_scalar_product gE GA (df x) (dg x)).
have nil : low (fun x => u x*g x) L0.
  move=> x sx gx ox; have [u0 f0] := @off x sx gx ox.
  rewrite /L0 u0 f0 /scalar_vector_product_linear_term scale0r mul0r addr0.
  split=> //; apply: hom_ext=> t.
  by rewrite hom_compE !(lin0 (hom_eval_linear _)) (lin0 (hom_linear _)).
have main := @aer_fit_base_displacement R n m U V W G K ou var stationary
  ow wg gu mg ck kw p a y s sp b _ _ _ _ (norm_class_scalar_product cu cg) d nil cv dv.
move: main; congr (is_measure_integral _ (real_total_integrand _) _).
apply: funext=> z.
rewrite /row /L0 /scalar_vector_product_linear_term (linD (hom_eval_linear _))
  (linZ (hom_eval_linear _)) hom_compE.
pose x := h (pos z).
change (v (pos z)*(F x (P z b)*g x+u x*D x (P z b))+
  u x*g x*J (pos z) (T z b) =
  g x*(v (pos z)*F x (P z b)+u x*J (pos z) (T z b))+
  u x*v (pos z)*D x (P z b)).
by ring.
Qed.

(** Source for [aer_fit_zero_sum]: blueprint eq:ce:moment.
    Every component variation has integral zero. *)
Lemma aer_fit_zero_sum (I : finType) (f : I -> L -> R) :
  (forall i, rhs (f i)) -> rhs (fun z => \sum_i f i z).
Proof.
move=> each.
have hm := measure_restrict_is_measure var.1 cut.
elim: (index_enum I)=> [|i D ih].
- have same : (fun z => \sum_(i <- [::]) f i z) = (fun _ => 0)
    by apply: funext=> z; rewrite big_nil.
  rewrite same; exact (real_total_zero_integral hm).
have same : (fun z => \sum_(j <- i :: D) f j z) =
    (fun z => f i z+\sum_(j <- D) f j z)
  by apply: funext=> z; rewrite big_cons.
have all := real_total_integral_add hm (each i) ih.
by rewrite same; rewrite add0r in all.
Qed.

(** Source for [aer_fit_row_difference]: blueprint eq:ce:moment.
    Subtract the horizontal tests from the vertical one. *)
Theorem aer_fit_row_difference (b : E) (w : 'I_m -> E)
    (g : 'I_m -> Y -> R) (D : 'I_m -> Y -> Q) :
  (forall i, U1 (g i) 1%N) -> (forall i x, du (g i) x (D i x)) ->
  rhs (fun z => row z b - \sum_(i<m)
    (g i (h (pos z))*row z (w i) +
      u (h (pos z))*v (pos z)*D i (h (pos z)) (P z (w i)))).
Proof.
move=> gc gd.
have first := @aer_fit_base_displacement R n m U V W G K ou var stationary
  ow wg gu mg ck kw p a y s sp b _ _ _ _ cu df off cv dv.
have each i := aer_fit_row_horizontal (w i) (gc i) (gd i).
have all := @aer_fit_zero_sum [the finType of 'I_m] _ each.
have result := real_total_integral_subtract (measure_restrict_is_measure var.1 cut) first all.
by rewrite subrr in result.
Qed.
End FitRowTests.
