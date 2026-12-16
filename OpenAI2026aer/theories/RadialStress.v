(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The stress term from differentiating the horizontal cutoff. *)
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
From OpenAI2026aer Require Import TubeMoments.
From OpenAI2026aer Require Import RadialLift StressReplacement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialStress.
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
Local Notation J := (Hom E (Hom E E)).
Variable Xi : E -> J.
Hypothesis tensor : @aer_reference_tensor R n m S Xi.
Local Notation j := (@aer_lift R n S Xi u).
Local Notation stress z := (aer_tilt_form (inc z).2 (v (pos z)) (j (pos z))).
Local Notation rr z := ((bdist (pos z))^+2).
Local Notation rad z := (g z * rr z).
Local Notation cost := (3*k * Num.sqrt (m%:R:R)).
Local Notation coef0 := (2 * p%:R+4:R).

(** Source for [aer_tube_radial_mass]: blueprint in:frequency,
    eq:in:horizontalidentity. This integral occurs in the
    derivative of the mass. *)
Lemma aer_tube_radial_mass :
  summable_real_functions V (fun z => rad z).
Proof.
have [same [Dt [st _]]] := aer_base_radius tube dist dp.
have point := @aer_position_continuous R n m U.
have ct : continuous (fun z : L => (rr z : line)).
  have eqn : (fun z : L => (rr z : line)) = (fun z : L => (t (pos z) : line)).
    by apply: funext=> z; rewrite (same _ (set_valP z)).
  rewrite eqn=> z.
  exact (@continuous_comp L X line pos t z (point z) (@aer_scalar_continuous_at R n U t
    (pos z) (norm_class_one_zero st) (set_valP z))).
exact: (aer_weighted_moments tube dist dp var proper ck ks a p4 r0 outside ct).2.
Qed.

(** Source for [aer_tube_stress_integral]: blueprint in:frequency,
    eq:in:horizontalidentity. Integrating the horizontal test
    gives the difference between the radial mass and the stress. *)
Theorem aer_tube_stress_integral (Z : E -> E) :
  var0 -> @is_euclidean_submanifold R n m 3 S ->
  norm_class GN GN setT Z 1%N ->
  (forall y, S y -> W y -> Z y = rho y *: u y) ->
  exists (Y : E -> Hom E E) (M0 W0 : R),
    [ /\ is_norm_class_one_field N N U (aer_lift S Xi Z) Y,
      int (fun z => rad z) M0,
      int (fun z => rad z * stress z) W0 &
      int (fun z => r^+2*(f z * IP (Y (pos z)) (T z))) (M0-W0) ].
Proof.
move=> stationary high cz same.
have lift := aer_lift_class tube high tensor cz.
have [Y dy] := (@norm_class_firstP R E E N N GN GN U _).1 lift.
have [M0 mi] := aer_tube_radial_mass.
have p3 := leq_trans (erefl true : (3 <= 4)%N) p4.
have [A [ai fi]] := aer_radial_integral_identity (aer_tube_open tube) var stationary
  proper (aer_nearest_class_one tube).1 ck ks p3 r0 (aer_base_radius tube dist dp)
  outside a dy.
exists Y,M0,(M0-A); split=> //; last by rewrite subKr.
have diff := real_total_integral_subtract var.1 mi fi.
move: diff; congr (is_measure_integral _ (real_total_integrand _) _).
apply: funext=> z.
have uz : U (pos z) := set_valP z.
by rewrite (aer_radial_lift_identity tube dist dp tensor same uz (inc z).2); ring.
Qed.
(** Source for [aer_tube_stress_difference]: blueprint in:frequency,
    eq:in:radialreplacement. The pointwise estimate uses the
    curvature bound at the projected point. *)
Lemma aer_tube_stress_difference (G0 R0 W0 : R) :
  0 <= a ->
  int (fun z => g z * (N (dz z))^+2) G0 ->
  int (fun z => rad z * b z) R0 ->
  int (fun z => rad z * stress z) W0 ->
  0 <= R0 /\ (W0-R0)^+2 <= R0*((cost*r)^+2*G0).
Proof.
move=> a0 gi ri wi.
apply: (@aer_stress_integral R L V var.1 (fun z => g z) (fun z => rr z)
  (fun z => b z) (fun z => (N (dz z))^+2) (fun z => stress z) r cost R0 G0 W0 _ ri gi wi).
apply: (measure_almost_everywhere_mono var.1 _ (measure_almost_everywhere_true var.1))=> z _.
have uz : U (pos z) := set_valP z.
have same := (aer_base_radius tube dist dp).1 _ uz.
have tx : 0 <= t (pos z) by rewrite same sqr_ge0.
split; first exact (mulr_ge0 a0 (andP (aer_psi_bounds p r tx)).1).
split; first exact: sqr_ge0.
split; first exact (andP (aer_radial_defect_bounds _ _)).1.
split; first exact: sqr_ge0.
split.
- move=> nz; rewrite -same; case: (leP (t (pos z)) (r^+2))=> // high.
  exfalso; apply: nz.
  have p2 := leq_trans (erefl true : (2 <= 4)%N) p4.
  by rewrite (aer_psi_outside p2 r0 (ltW high)) mulr0.
rewrite [cost^+2]exprMn sqr_sqrtr ?ler0n //.
exact: (aer_lifted_stress tube dist dp tensor uz (inc z).2).
Qed.

(** Source for [aer_tube_stress_replacement]: blueprint in:frequency,
    eq:in:radialreplacement, second display. *)
Theorem aer_tube_stress_replacement (d D0 H0 R0 W0 : R) :
  0 <= a -> 0 <= d -> 0 <= D0 -> 0 <= H0 ->
  (forall x, U x -> measure_support mu x -> t x < r^+2 -> N (disp x) <= d*r) ->
  int (fun z => r^+2 * (f z * tilt z)) D0 ->
  int (fun z => g z * (N (dz z))^+2 * factor z) H0 ->
  int (fun z => rad z * b z) R0 ->
  int (fun z => rad z * stress z) W0 ->
  `|W0-R0| <= cost*r*Num.sqrt (R0*H0) + cost*r*d*coef0*(D0+R0).
Proof.
move=> a0 d0 e0 h0 height ei hi ri wi.
have [J0 [G0 [_ gi _ upper]]] := aer_tube_weight_comparison dist dp var proper ck ks
  p4 r0 outside a0 d0 height ei hi ri.
have [nonneg sq] := aer_tube_stress_difference a0 gi ri wi.
have c0 := mulr_ge0 (mulr_ge0 (ler0n R 3) (aer_tube_curvature tube))
  (sqrtr_ge0 (m%:R:R)).
have pp : 1 <= coef0 by have := (ler0n R p); lra.
exact: (aer_radial_cross_bound nonneg e0 h0 (mulr_ge0 c0 (ltW r0)) d0 pp
  (aer_second_moment_error nonneg e0 upper) sq).
Qed.
End RadialStress.
