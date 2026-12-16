(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The two finite integrals in the radial test. *)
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
From OpenAI2026aer Require Import LocalStationarity ProjectionMass.
From OpenAI2026aer Require Import RadialKernel RadialWeights PositivePower.
From Federer Require Import NormClassZeroTopology ScalarNormExtendedEmbedding
  EuclideanDistributionMeasureContext InnerNormedTopology RadonBorelRegularity
  MeasureSupport TopologicalProductMaps FiniteInnerPairingMeasurable.
From Allard Require Import AllardLocalLimitStationary AllardImageVarifoldMaps.
From OpenAI2026aer Require Import ProjectionMass BundleIntegrals BorelJacobian VariationContinuity.
From OpenAI2026aer Require Import WeightedStationarity.
From OpenAI2026aer Require Import BundleCut.
From OpenAI2026aer Require Import RadialField TubeStationarity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TubeRadialIntegral.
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
Hypotheses (ou : open U) (var : allard_local_varifold V) (stationary : var0).
Variables (P : X -> X) (S K : set X).
Hypotheses (proper : @aer_proper_on_support R n m U V P S)
  (cp : norm_class GN GN U P 1%N) (ck : compact K) (ks : K `<=` S).
Variables (t rho : X -> R) (v : X -> E) (p : nat) (r : R).
Hypotheses (p3 : (3 <= p)%N) (r0 : 0 < r)
  (radial : @aer_squared_radius R n U t rho v)
  (outside : forall x, U x -> ~ K (P x) -> r^+2 <= t x).
Local Notation HN := (inner_metric_space (hom_inner_productP hB hB (@coordinate_basisP R n))).

(** Source for [aer_tube_divergence_summable]: blueprint in:frequency,
    eq:in:normalflux and eq:in:horizontalidentity. *)
Lemma aer_tube_divergence_summable (g : E -> E) (Dg : E -> Hom E E) :
  is_norm_class_one_field N N U g Dg ->
  summable_real_functions V (fun z =>
    aer_phi p r (t (pos z))*IP (Dg (pos z)) (T z)).
Proof.
move=> dg.
have [Dw [sw _]] := aer_phi_field r p3 radial.
apply: (@aer_bundle_summable R n m U S P V var proper K _ ck ks); last first.
  move=> z out.
  have p0 := leq_trans (erefl true : (1 <= 3)%N) p3.
  by rewrite (aer_phi_outside p0 r0 (@outside (pos z) (set_valP z) out)) mul0r.
have point := @aer_position_continuous R n m U.
have ci : continuous inc := @metric_subset_inclusion_continuous R GB (pt @^-1` U).
have ct : continuous (fun z : L => (T z : HN)).
  apply: (@continuous_function_composition _ GB HN inc (fun z => (set_val z.2 : HN)) ci).
  apply: (@continuous_function_composition GB (projection_grassmann R n m) HN (fun z => z.2)
    (fun T => (set_val T : HN)) (@grassmann_bundle_plane_continuous R n m)).
  exact: metric_subset_inclusion_continuous.
move=> z.
have uz : U (pos z) := set_valP z.
have c1 := continuous_comp (point z) (@aer_scalar_continuous_at R n U
  (fun x => aer_phi p r (t x)) (pos z) (norm_class_one_zero sw) uz).
have c2 := continuous_comp (point z)
  (@aer_differential_continuous_at R n U g Dg dg ou (pos z) uz).
have c3 : {for z, continuous (fun q => ((Dg (pos q) : HN), (T q : HN)))}.
  exact: (cvg_pair c2 (ct z)).
have c4 := continuous_comp c3
  (@inner_pairing_joint_continuous R (Hom E E) IP
    (hom_inner_productP hB hB (@coordinate_basisP R n)) (Dg (pos z),T z)).
exact: (cvgM c1 c4).
Qed.

(** Source for [aer_radial_integral_identity]: blueprint in:frequency,
    eq:in:normalflux and eq:in:horizontalidentity. The second
    integrand is the difference of two summable functions, also
    when v is discontinuous on the central fibre. *)
Theorem aer_radial_integral_identity (g : E -> E) (Dg : E -> Hom E E) (a : R) :
  is_norm_class_one_field N N U g Dg ->
  exists F : R,
    int (fun z => r^+2 * (a*aer_phi p r (t (pos z)) * IP (Dg (pos z)) (T z))) F /\
    int (fun z => a*aer_psi p r (t (pos z)) * rho (pos z) *
      B (g (pos z)) (T z (v (pos z)))) F.
Proof.
move=> sg.
have [b ib] := aer_tube_divergence_summable sg.
have it := real_total_integral_scale var.1 (r^+2) (real_total_integral_scale var.1 a ib).
have normed : int (fun z => r^+2 * (a*aer_phi p r (t (pos z)) *
    IP (Dg (pos z)) (T z))) (r^+2*(a*b)).
  move: it; congr (is_measure_integral _ (real_total_integrand _) _).
  by apply: funext=> z; rewrite -[a * _ * _]mulrA.
exists (r^+2*(a*b)); split=> //.
have raw := aer_radial_stationarity ou var stationary proper cp ck ks p3 r0 radial outside a sg.
have diff := real_total_integral_subtract var.1 normed raw.
rewrite subr0 in diff.
move: diff; congr (is_measure_integral _ (real_total_integrand _) _).
by apply: funext=> z; rewrite subKr.
Qed.
End TubeRadialIntegral.
