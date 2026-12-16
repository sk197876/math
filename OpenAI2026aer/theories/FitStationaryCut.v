(** OpenAI (2026), Lemma 7.1. Stationarity on the restricted bundle of a fitting cylinder *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitStationaryCut.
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


(** Source for [aer_fit_stationary_cut]: blueprint ce:fit.
    Localise in the ambient space only after specifying the test
    on the open chart. On the support of the varifold both the test
    and its derivative must vanish outside the compact inner set. *)
Theorem aer_fit_stationary_cut g F :
  norm_class GN GN W g 1%N ->
  (forall x, W x -> has_norm_differential N N W g x (F x)) ->
  (forall x, measure_support mu x -> G x -> ~ K x -> g x = 0 /\ F x = 0) ->
  is_measure_integral (measure_restrict V cut)
    (real_total_integrand (fun z => IP (F (pos z)) (T z))) 0%E.
Proof.
move=> cg dg off.
have [chi [dchi [O [C [M [[oo [ko one]] [cc [cw cut0]] _ [smo _] _]]]]]] :=
  @allard_radial_smooth_localisation R n W K ow ck kw.
have cs := norm_class_open_restriction (fun x (_ : W x) => I)
  (fun x wx => (norm_class_continuous cg wx).1) (smo 1%N).
have [d sc] := (@norm_class_firstP R E R^o N abs GN GA W chi).1 cs.
have nil x (wx : W x) (kx : K x) : d x = 0.
  have opens := (inner_norm_openP hB O).1 oo.
  have ox := (norm_domain_interior_neighbourhood GN O x).2
    (open_nbhs_nbhs (conj opens (ko x kx))).
  have local := norm_class_one_differential sc wx.
  have inside := norm_domain_intersection_interior (norm_differential_interior local) ox.
  have part := norm_differential_restrict (@subIsetl X W O) inside local.
  have same y (hy : (W `&` O) y) : chi y = 1 by exact: (one y hy.2).
  exact (norm_differential_unique GN GA
    (norm_differential_domain_agreement GN same part)
    (norm_differential_constant GN GA 1 inside)).
have zero x (_ : W x) (out : ~ C x) : chi x *: g x = 0 by rewrite (cut0 x out).1 scale0r.
pose Q x := scalar_vector_product_linear_term (chi x) (g x) (d x) (F x).
have dQ x (wx : W x) : has_norm_differential N N W (fun q => chi q *: g q) x (Q x).
  exact: (norm_differential_scalar_product GN GN
    (norm_class_one_differential sc wx) (dg x wx)).
have main := aer_subdomain_stationarity ou var stationary ow (subset_trans wg gu)
  cc cw (norm_class_scalar_product cs cg) dQ zero.
apply: (proj2 (@restricted_integral_zero_extension_iff R L V var.1 cut _ _ mg)).
apply: (proj2 (@aer_restricted_integral R L cut V _ 0)).
apply: (measure_integral_almost_equal var.1 main).
apply: (measure_null_subset var.1 _ (radon_support_complement_null var.1 var.2))
  => z bad sz.
have support := (aer_bundle_support var sz).2.
apply: bad.
exists (aer_restricted_real cut (fun q => IP (F (pos q)) (T q)) z)%:E.
split; last exact/real_total_integrand_graph.
rewrite real_total_integrand_graph /aer_bundle_cut /aer_restricted_real /cut /=.
have prod := @allard_first_variation_scalar_product_integrand R n m chi g d F (inc z).
change (IP (Q (pos z)) (T z) =
  chi (pos z)*IP (F (pos z)) (T z) + d (pos z) (T z (g (pos z)))) in prod.
rewrite prod.
case: (pselect (K (pos z)))=> kz.
- have wz := @kw _ kz.
  by rewrite (asboolT wz) (asboolT (@wg _ wz)) (one _ (ko _ kz)) (nil _ wz kz)
    (lin0 (hom_eval_linear _)) mul1r addr0.
case: asboolP=> wz.
- have gz := @wg _ wz.
  have [g0 f0] := off _ support gz kz.
  by rewrite (asboolT gz) g0 f0 (lin0 (hom_linear _)) (lin0 (hom_linear _))
    (bil0l (inner_bilinear (hom_inner_productP hB hB (@coordinate_basisP R n))))
    mulr0 addr0.
case: asboolP=> // gz.
by rewrite (off _ support gz kz).2
  (bil0l (inner_bilinear (hom_inner_productP hB hB (@coordinate_basisP R n)))).
Qed.
End FitStationaryCut.
