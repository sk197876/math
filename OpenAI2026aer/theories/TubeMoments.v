(** OpenAI (2026), Lemma 8.2, blueprint in:new-variables.
    Summability on the part of the tube over a compact subset of
    the reference surface. *)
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
From OpenAI2026aer Require Import TubeRadialIntegral.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormDifferentialLocal NormDifferentialDirectional
  NormDifferentialFiniteCalculus GrassmannAbbreviations EuclideanInnerProduct
  HilbertFormCompactness InnerProductUP InnerProductLaws InnerNorm HomInner
  EuclideanHomOperator FiniteCoordinates TangentConeUP NormalConeUP
  EuclideanSubmanifoldUP InnerMetric.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardHomInnerProduct AllardOrthogonalProjectors AllardGrassmann.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity
  HeightCurvatureSecondForm HeightProjectorPairings ShapeOperatorContraction.
From OpenAI2026aer Require Import NearestTube NearestDifferential TangentTensor
  OperatorCalculus TangentRegularity ShapeTrace LiftField LiftNormal
  TensorDerivative MeanField RelativeDerivative LiftCurvature TiltBlock
  ShapeInverse LiftBlocks LiftEstimate LiftPointwise.

From mathcomp Require Import realfun normedtype.
From Federer Require Import MetricSubsetBackground InnerNormedTopology RealMetricBackground
  MeasureUP MeasureBasic MeasureSupport MeasureIntegralUP MeasureSubsetIntegral
  SummableRealFunctionUP SummableRealArithmetic MeasurePushforward
  HausdorffMeasure HomSpaceTopology.
From Allard Require Import AllardVarifolds AllardLocalVarifolds AllardCompactnessStatement
  AllardLocalFirstVariation AllardProjectionContinuity AllardImageVarifoldMaps.
From OpenAI2026aer Require Import TubeTilt CountIntegral ProjectionMass
  ReferenceWeight TubeJacobian ChartLocal BorelJacobian.
From OpenAI2026aer Require Import VariationContinuity ScaledVariation BundleIntegrals.
From Allard Require Import AllardFiniteMeanCurvature.
From OpenAI2026aer Require Import RadialProjection NormalFlux NormalTrace IntegralCauchy
  WeightIdentity WeightComparison NormalError.
From OpenAI2026aer Require Import NormalTest ProjectedRadius BaseDistance RadialShape.

From Federer Require Import RadonSupport.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TubeMoments.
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
Variables (S K : set X) (k : R).
Local Notation P := (@federer1959_nearest_point R n (closure S)).
Local Notation base := (fun z : L => P (pos z)).
Local Notation disp := (fun x : X => x-P x).
Local Notation dz := (fun z : L => disp (pos z)).
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Variables (W : set X) (s rho : X -> R) (u : X -> E).
Hypotheses (tube : @aer_nearest_tube R n m S U k)
  (dist : @aer_base_distance R n U m S W s rho u).
Local Notation surface := (aer_tube_manifold tube).
Variable F : E -> Hom E E.
Hypothesis dp : is_norm_class_one_field N N U P F.
Local Notation t := (fun x : X => s (P x)).
Local Notation bdist := (fun x : X => rho (P x)).
Local Notation v := (fun x : X => F x (u (P x))).
Hypotheses (var : allard_local_varifold V)
  (proper : @aer_proper_on_support R n m U V P S)
  (ck : compact K) (ks : K `<=` S).
Variables (p : nat) (r a : R).
Hypotheses (p4 : (4 <= p)%N) (r0 : 0 < r)
  (outside : forall x, U x -> ~ K (P x) -> r^+2 <= t x).
Local Notation f z := (a*aer_phi p r (t (pos z))).
Local Notation g z := (a*aer_psi p r (t (pos z))).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation b z := (aer_radial_defect (inc z).2 (v (pos z))).
Local Notation factor z := (aer_radial_factor (inc z).2 (v (pos z))).
Local Notation flux z := (g z * bdist (pos z) * B (dz z) (T z (v (pos z)))).

(** Source for [aer_tube_moment]: blueprint in:new-variables,
    eq:in:variables. The weight vanishes at the edge of the
    compact set K. *)
Theorem aer_tube_moment (j : nat) (c : R) (w : L -> line) :
  (3 <= j)%N -> continuous w ->
  summable_real_functions V (fun z => c*aer_phi j r (t (pos z)) * w z).
Proof.
move=> j3 cw.
have [Dw [sw _]] := aer_phi_field r j3 (aer_base_radius tube dist dp).
apply: (@aer_bundle_summable R n m U S P V var proper K _ ck ks); last first.
  move=> z out.
  have j0 := leq_trans (erefl true : (1 <= 3)%N) j3.
  by rewrite (aer_phi_outside j0 r0 (@outside (pos z) (set_valP z) out)) mulr0 mul0r.
have point := @aer_position_continuous R n m U.
move=> z.
have uz : U (pos z) := set_valP z.
have c1 := continuous_comp (point z) (@aer_scalar_continuous_at R n U
  (fun x => aer_phi j r (t x)) (pos z) (norm_class_one_zero sw) uz).
change ((fun q : L => c*aer_phi j r (t (pos q))*w q)
  @ z --> (c*aer_phi j r (t (pos z))*w z : R^o)).
exact: (cvgM (cvgM (@cvg_cst _ c L (nbhs z) _) c1) (cw z)).
Qed.

(** Source for [aer_weighted_moments]: blueprint in:new-variables,
    eq:in:weightcomparison. *)
Theorem aer_weighted_moments (w : L -> line) :
  continuous w ->
  summable_real_functions V (fun z => f z * w z) /\
  summable_real_functions V (fun z => g z * w z).
Proof.
move=> cw; split.
- exact: aer_tube_moment (leq_trans (erefl true : (3 <= 4)%N) p4) cw.
have j3 : (3 <= p.-1)%N by case: p p4=> [|p0].
have same : (fun z => g z * w z) =
    (fun z => a*(2 * p%:R)*aer_phi p.-1 r (t (pos z)) * w z).
  by apply: funext=> z; rewrite /aer_psi; ring.
rewrite same; exact: aer_tube_moment j3 cw.
Qed.
(** Source for [aer_tube_height_continuous]: blueprint in:new-variables,
    eq:in:weightcomparison. This is the uncorrected second moment. *)
Lemma aer_tube_height_continuous :
  continuous (fun z : L => ((N (dz z))^+2 : line)).
Proof.
have cf := @aer_projected_continuous R n m U P F dp.
have c0 := inner_metric_continuousB (@aer_position_continuous R n m U) cf.
have norm : continuous (fun q : X => (N q : line)) := norm_continuous.
have sq : continuous (fun t : line => (t^+2 : line)).
  change (continuous (fun t : R^o => t^+2)).
  rewrite (funext (fun x : R^o => expr2 x))=> t0.
  by apply: cvgM; exact: cvg_id.
exact: (continuous_function_composition (continuous_function_composition c0 norm) sq).
Qed.

(** Source for [aer_tube_weight_comparison]: blueprint in:new-variables,
    eq:in:weightcomparison, first and second inequalities. *)
Theorem aer_tube_weight_comparison (d D0 H0 R0 : R) :
  0 <= a -> 0 <= d ->
  (forall x, U x -> measure_support mu x -> t x < r^+2 -> N (disp x) <= d*r) ->
  int (fun z => r^+2 * (f z * tilt z)) D0 ->
  int (fun z => g z * (N (dz z))^+2 * factor z) H0 ->
  int (fun z => g z * (bdist (pos z))^+2 * b z) R0 ->
  exists J G0 : R, [ /\ int (fun z => f z * (N (dz z))^+2) J,
    int (fun z => g z * (N (dz z))^+2) G0,
    J <= H0+d^+2*D0 & G0 <= H0+d^+2*(2 * p%:R*D0+4*R0) ].
Proof.
move=> a0 d0 height ei hi ri.
have [[J ji] [G0 gi]] := aer_weighted_moments aer_tube_height_continuous.
exists J,G0.
have p2 := leq_trans (erefl true : (2 <= 4)%N) p4.
have comp := @aer_weight_comparison R L V var.1 p r d (fun _ => a)
  (fun z => (bdist (pos z))^+2) (fun z => (N (dz z))^+2)
  tilt (fun z => b z) (fun z => factor z) H0 D0 R0 J G0 p2 r0.
have same z : t (pos z) = (bdist (pos z))^+2 :=
  (aer_base_radius tube dist dp).1 _ (set_valP z).
have res : J <= H0+d^+2*D0 /\ G0 <= H0+d^+2*(2 * p%:R*D0+4*R0).
  apply: comp; last 5 first.
  - by move: hi; under eq_fun do rewrite same.
  - by move: ei; under eq_fun do rewrite same.
  - by move: ri; under eq_fun do rewrite same.
  - by move: ji; under eq_fun do rewrite same.
  - by move: gi; under eq_fun do rewrite same.
  apply: (@measure_almost_everywhere_mono R L V var.1 (measure_support V)
    _ _ (radon_support_complement_null var.1 var.2))=> z sz.
  have [uq sq] := @aer_bundle_support R n m U V var z sz.
  have [he hb] := aer_base_factor tube dist dp uq (inc z).2.
  split; first exact: sqr_ge0.
  split; first exact: sqr_ge0.
  split=> //; split; first exact: aer_radial_factor_bounds.
  split=> //; split=> // small.
  have sm : t (pos z) < r^+2 by rewrite same.
  have bound := height _ uq sq sm.
  rewrite -exprMn; exact: (lerXn2r 2 (inner_norm_nonnegative hB _) (mulr_ge0 d0 (ltW r0)) bound).
by split=> //; [exact res.1 | exact res.2].
Qed.
End TubeMoments.
