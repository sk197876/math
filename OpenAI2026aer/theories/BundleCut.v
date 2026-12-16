(** OpenAI (2026), Lemma 2.1, blueprint lt:monotonicity.
    Extend scalar integrands from an open part of the bundle. *)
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

From Federer Require Import NormClassZeroTopology ScalarNormExtendedEmbedding
  EuclideanDistributionMeasureContext InnerNormedTopology RadonBorelRegularity
  MeasureSupport TopologicalProductMaps FiniteInnerPairingMeasurable.
From Allard Require Import AllardLocalLimitStationary AllardImageVarifoldMaps.
From OpenAI2026aer Require Import ProjectionMass BundleIntegrals BorelJacobian VariationContinuity.
From OpenAI2026aer Require Import WeightedStationarity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BundleCut.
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
Local Notation cut := (@aer_bundle_cut R n m U W).
Local Notation HN := (inner_metric_space
  (hom_inner_productP hB hB (@coordinate_basisP R n))).
Hypotheses (var : allard_local_varifold V) (ow : open W) (wu : W `<=` U).

(** Source for [aer_scalar_continuous_at]: blueprint lt:monotonicity,
    following eq:lt:mon:cutoff. *)
Lemma aer_scalar_continuous_at (f : E -> R) x :
  norm_class_zero N abs W f -> W x -> {for x, continuous (f : X -> line)}.
Proof.
move=> smooth wx.
have cf := @norm_class_zero_continuous_at R E R^o N abs GN GA W f x smooth wx.
have in0 := @euclidean_distribution_inner_to_norm R n x.
exact (continuous_comp (continuous_comp in0 cf) (@scalar_norm_real_identity_continuous R (f x))).
Qed.

(** Source for [aer_cut_summable]: blueprint lt:monotonicity,
    following eq:lt:mon:cutoff. No bound on the measure near
    the boundary of the domain is required. *)
Lemma aer_cut_summable (K : set X) (h : L -> line) :
  compact K -> K `<=` W ->
  (forall z, W (pos z) -> {for z, continuous h}) ->
  (forall z, W (pos z) -> ~ K (pos z) -> h z = 0) ->
  summable_real_functions V (cut h).
Proof.
move=> ck kw ch off.
have pre := @allard_local_compact_preimage R n m U K ck (subset_trans kw wu).
have cp := @aer_position_continuous R n m U.
have outside z : ~ K (pos z) -> cut h z = 0.
  move=> out; rewrite /aer_bundle_cut; case: asboolP=> // wz; exact: off.
apply: (@aer_continuous_on_support_summable R [the topologicalType of L] V
  var.1 var.2 _ _ pre _ (fun z _ => outside z)).
move=> z A ha; case: (pselect (W (pos z)))=> wz.
- have nearW : nbhs z (pos @^-1` W) := cp z W (@ow _ wz).
  rewrite /aer_bundle_cut (asboolT wz) in ha.
  have nearh : nbhs z (h @^-1` A) := ch z wz A ha.
  apply: (filterS _ (filterI nearW nearh))=> q [wq aq].
  change (A (cut h q)); by rewrite /aer_bundle_cut (asboolT wq).
have nz : ~ K (pos z) by move=> kz; apply: wz; exact: kw.
rewrite (outside _ nz) in ha.
have ok := closed_openC (compact_closed (@metric_hausdorff R X) ck).
have nearK : nbhs z (pos @^-1` (~` K)) := cp z _ (@ok _ nz).
apply: (filterS _ nearK)=> q out.
change (A (cut h q)); rewrite (outside q out); exact: nbhs_singleton ha.
Qed.
(** Source for [aer_weighted_divergence_summable]: blueprint
    lt:monotonicity, proof of item:lt:mon:mean. *)
Lemma aer_weighted_divergence_summable (K : set X) (w : E -> R)
    (g : E -> E) (Dg : E -> Hom E E) :
  compact K -> K `<=` W -> norm_class_zero N abs W w ->
  (forall x, W x -> ~ K x -> w x = 0) ->
  is_norm_class_one_field N N W g Dg ->
  summable_real_functions V (cut (fun z => w (pos z)*IP (Dg (pos z)) (T z))).
Proof.
move=> ck kw cw off dg; apply: (aer_cut_summable ck kw).
- have cp := @aer_position_continuous R n m U.
  have ci : continuous inc := @metric_subset_inclusion_continuous R GB (pt @^-1` U).
  have ct : continuous (fun z : L => (T z : HN)).
    move=> z; exact (continuous_comp (ci z) (continuous_comp
      (@grassmann_bundle_plane_continuous R n m (inc z))
      (@metric_subset_inclusion_continuous R HN _ (inc z).2))).
  move=> z wz.
  have c1 := continuous_comp (cp z) (@aer_scalar_continuous_at w (pos z) cw wz).
  have c2 := continuous_comp (cp z)
    (@aer_differential_continuous_at R n W g Dg dg ow (pos z) wz).
  have c3 : {for z, continuous (fun q => ((Dg (pos q) : HN), (T q : HN)))}.
    exact: (cvg_pair c2 (ct z)).
  have c4 := continuous_comp c3
    (@inner_pairing_joint_continuous R (Hom E E) IP
      (hom_inner_productP hB hB (@coordinate_basisP R n)) (Dg (pos z),T z)).
  exact: (cvgM c1 c4).
by move=> z wz out; rewrite (off _ wz out) mul0r.
Qed.
End BundleCut.
