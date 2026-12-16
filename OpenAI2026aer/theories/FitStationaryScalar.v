(** OpenAI (2026), Lemma 7.1. Rank one variations and their products in the fitting cylinder *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitStationaryScalar.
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
Local Notation int a b := (is_measure_integral V (real_total_integrand a) b%:E).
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


(** Source for [aer_fit_stationary_direction]: blueprint ce:fit.
    The ambient direction is constant. Its product with a scalar
    test supplies the horizontal and vertical variations. *)
Lemma aer_fit_stationary_direction (b : E) (u : E -> R) (F : E -> H) :
  scalar u 1%N -> (forall x, W x -> ds u x (F x)) -> vanish u F ->
  rhs (fun z => F (pos z) (T z b)).
Proof.
move=> cu du off.
have ib x (wx : W x) := norm_differential_interior (du x wx).
have cb := @norm_class_constant R E E N N GN GN W b 1 ib.
pose D x := scalar_vector_product_linear_term (u x) b (F x) (0 : Hom E E).
have d x (wx : W x) :
    has_norm_differential N N W (fun y => u y *: b) x (D x).
  exact: (norm_differential_scalar_product GN GN (du x wx)
    (norm_differential_constant GN GN b (ib x wx))).
have nil x (sx : measure_support mu x) (gx : G x) (ox : ~ K x) : u x *: b = 0 /\ D x = 0.
  have [u0 f0] := off x sx gx ox.
  rewrite /D u0 f0 /scalar_vector_product_linear_term !scale0r addr0.
  split=> //; apply: hom_ext=> v.
  by rewrite hom_compE !(lin0 (hom_eval_linear _)) (lin0 (hom_linear _)).
have main := @aer_fit_stationary_cut R n m U V W G K ou var stationary
  ow wg gu mg ck kw _ D (norm_class_scalar_product cu cb) d nil.
move: main; congr (is_measure_integral _ (real_total_integrand _) _).
apply: funext=> z.
have prod := @allard_first_variation_scalar_product_integrand R n m
  u (fun _ => b) F (fun _ => 0) (inc z).
change (IP (D (pos z)) (T z) = u (pos z)*IP 0 (T z) + F (pos z) (T z b)) in prod.
by rewrite prod (bil0l (inner_bilinear (hom_inner_productP hB hB
  (@coordinate_basisP R n)))) mulr0 add0r.
Qed.

(** Source for [aer_fit_stationary_product]: blueprint ce:fit.
    The first factor carries the support condition. The second
    will be a component of the displacement from the graph. *)
Theorem aer_fit_stationary_product (b : E) (u v : E -> R) (F J : E -> H) :
  scalar u 1%N -> (forall x, W x -> ds u x (F x)) -> vanish u F ->
  scalar v 1%N -> (forall x, W x -> ds v x (J x)) ->
  rhs (fun z => v (pos z)*F (pos z) (T z b) + u (pos z)*J (pos z) (T z b)).
Proof.
move=> cu du off cv dv.
pose M x := scalar_vector_product_linear_term (u x) (v x : R^o) (F x) (J x).
have d x (wx : W x) : ds (fun y => u y*v y) x (M x).
  exact: (norm_differential_scalar_product GN GA (du x wx) (dv x wx)).
have nil : vanish (fun x => u x*v x) M.
  move=> x sx gx ox; have [u0 f0] := off x sx gx ox.
  rewrite /M u0 f0 /scalar_vector_product_linear_term scale0r mul0r addr0.
  split=> //; apply: hom_ext=> z.
  by rewrite hom_compE !(lin0 (hom_eval_linear _)) (lin0 (hom_linear _)).
have main := aer_fit_stationary_direction b (norm_class_scalar_product cu cv) d nil.
move: main; congr (is_measure_integral _ (real_total_integrand _) _).
apply: funext=> z.
rewrite /M /scalar_vector_product_linear_term (linD (hom_eval_linear _))
  (linZ (hom_eval_linear _)) hom_compE.
by rewrite [v (pos z)*_]mulrC.
Qed.
End FitStationaryScalar.
