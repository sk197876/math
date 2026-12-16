(** OpenAI (2026), Lemma 2.1(3)–(4), blueprint lt:monotonicity.
    Multiply a field of class one by a scalar function on an open set. *)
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
From OpenAI2026aer Require Import StationaryTests.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedStationarity.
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

(** Source for [aer_bundle_cut]: blueprint lt:monotonicity,
    item:lt:mon:weak. Extend the integrand by zero from the
    bundle over W. *)
Definition aer_bundle_cut (h : L -> R) z :=
  if `[<W (pos z)>] then h z else 0.

Hypotheses (ou : open U) (var : allard_local_varifold V) (stationary : var0)
  (ow : open W) (wu : W `<=` U).

(** Source for [aer_subdomain_stationarity]: blueprint lt:new-class-one,
    used in eq:lt:mon:identity. The support condition concerns only
    the values on W. *)
Theorem aer_subdomain_stationarity (K : set X) (g : E -> E) (Dg : E -> Hom E E) :
  compact K -> K `<=` W -> norm_class GN GN W g 1%N ->
  (forall x, W x -> has_norm_differential N N W g x (Dg x)) ->
  (forall x, W x -> ~ K x -> g x = 0) ->
  int (aer_bundle_cut (fun z => IP (Dg (pos z)) (T z))) 0.
Proof.
move=> ck kw cg dg off.
pose h x := if `[<W x>] then g x else 0.
have agree x (wx : W x) : g x = h x by rewrite /h (asboolT wx).
have ch := norm_class_domain_agreement agree cg.
have [F smooth] := (@norm_class_firstP R E E N N GN GN W h).1 ch.
have eqn x (wx : W x) : F x = Dg x.
  exact: (norm_differential_unique GN GN (norm_class_one_differential smooth wx)
    (norm_differential_domain_agreement GN agree (dg x wx))).
pose C := @Build_smooth_compact_set R E N GN W K kw
  ((inner_norm_compact_topology_iff hB K).1 ck).
have zero x : ~ K x -> h x = 0.
  move=> out; rewrite /h; case: asboolP=> // wx; exact: off.
have test0 := @aer_class_one_stationarity R n m U V ou var W h F C
  stationary ow wu smooth zero.
have inj : injective inc by move=> z z'; exact: allard_metric_subset_eq.
have raw := (@allard_injective_pushforward_integral R L GB V inc
  (@simplified_first_variation_integrand R n m (mk2_height_extend_differential W F))
  _ var.1 inj).1 test0.
move: raw; congr (is_measure_integral _ (real_total_integrand _) _); apply: funext=> z.
rewrite /aer_bundle_cut /simplified_first_variation_integrand /mk2_height_extend_differential.
case: asboolP=> wz; first by rewrite (eqn _ wz).
exact: (bil0l (inner_bilinear (hom_inner_productP hB hB (@coordinate_basisP R n)))).
Qed.
(** Source for [aer_weighted_stationarity]: blueprint lt:monotonicity,
    eq:lt:mon:identity and item:lt:mon:mean. Write the rank one
    term as the scalar differential applied to the projected field. *)
Theorem aer_weighted_stationarity (K : set X) (w : E -> R) (Dw : E -> H)
    (g : E -> E) (Dg : E -> Hom E E) :
  compact K -> K `<=` W ->
  is_norm_class_one_field N abs W w Dw ->
  is_norm_class_one_field N N W g Dg ->
  (forall x, W x -> ~ K x -> w x *: g x = 0) ->
  int (aer_bundle_cut (fun z =>
    w (pos z)*IP (Dg (pos z)) (T z) + Dw (pos z) (T z (g (pos z))))) 0.
Proof.
move=> ck kw sw sg off.
have cw := (@norm_class_firstP R E R^o N abs GN GA W w).2 (ex_intro _ Dw sw).
have cg := (@norm_class_firstP R E E N N GN GN W g).2 (ex_intro _ Dg sg).
have ch := norm_class_scalar_product cw cg.
pose M x := scalar_vector_product_linear_term (w x) (g x) (Dw x) (Dg x).
have d x (wx : W x) : has_norm_differential N N W (fun q => w q *: g q) x (M x).
  exact: (norm_differential_scalar_product GN GN
    (norm_class_one_differential sw wx) (norm_class_one_differential sg wx)).
have raw := aer_subdomain_stationarity ck kw ch d off.
move: raw; congr (is_measure_integral _ (real_total_integrand (aer_bundle_cut _)) _).
apply: funext=> z.
exact (@allard_first_variation_scalar_product_integrand R n m w g Dw Dg (inc z)).
Qed.
End WeightedStationarity.
