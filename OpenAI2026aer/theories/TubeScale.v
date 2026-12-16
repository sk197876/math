(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The estimates at a fixed logarithmic scale. *)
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
From OpenAI2026aer Require Import RadialStress VariationError TiltSpectrum
  HorizontalError TiltDeviation.
From Federer Require Import MeasurePushforward MeasureSubsetIntegral HausdorffMeasure.
From Allard Require Import AllardLocalIntegralDensity.
From OpenAI2026aer Require Import HorizontalTest BaseWeight MassExcess MassLinear RealIntegrals.
From OpenAI2026aer Require Import HorizontalBalance.
From OpenAI2026aer Require Import NormalFrequency HorizontalIdentity HorizontalRatio.
From OpenAI2026aer Require Import HorizontalFrequency HeightFrequency HalfGradient
  FrequencyBounds CollarRatios.
From OpenAI2026aer Require Import FrequencyTube FrequencyErrors.
From Federer Require Import RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import TubeEstimates RadialDifferentiation TubeRates
  InwardBootstrap InwardRates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TubeScale.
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
Variable p : nat.
Hypothesis p4 : (4 <= p)%N.
Local Notation J := (Hom E (Hom E E)).
Variable Xi : E -> J.
Hypothesis tensor : @aer_reference_tensor R n m S Xi.
Local Notation cost := (3*k * Num.sqrt (m%:R:R)).
Local Notation coef0 := (2 * p%:R+4:R).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation HN := (inner_metric_space (hom_inner_productP hB hB (@coordinate_basisP R n))).
Variables (Z : E -> E) (DZ D : E -> Hom E E).
Local Notation lift := (@aer_lift R n S Xi Z).
Local Notation dn := (@aer_normal_derivative R n m S D).
Local Notation weight := (@aer_tube_weight R n m S U Xi D true).
Local Notation G0 := (@aer_horizontal_test R n m S DZ).
Local Notation div y := (IP (DZ y) (tau y)).
Local Notation lc := (@aer_horizontal_constant R m k).

Variable q : R.
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation nu := (measure_pushforward P mu).
Local Notation mass := (aer_mass_excess S nu Ha q).
Local Notation defect y := (div y-m%:R).
Hypotheses (ow : open W) (kw : K `<=` W)
  (field : is_norm_class_one_field N N setT Z DZ)
  (tang : forall y, S y -> norm_tangent_cone N S y (Z y))
  (zrad : forall y, S y -> W y -> Z y = rho y *: u y).
Variable Q : R.
Hypotheses (mn : (m <= n)%N) (high : @is_euclidean_submanifold R n m 3 S)
  (dh : @aer_tangential_derivative R n m S (aer_mean_field Xi) D)
  (curv : @aer_tensor_derivative_bound R n S k Xi)
  (stationary : var0).
Variables (D0 c C0 c1 : R).
Local Notation normd := (fun y => `|(dn y : HN)|).
Local Notation wc := (aer_trace_coefficient (m%:R:R) k*(1+C0)).
Local Notation hq := (26*k+4*Q).
Local Notation hl := ((m%:R+6)*(24*k)+(4 * m%:R+8)*hq).
Local Notation err := (aer_frequency_error_coefficient m%:R k Q wc hl cost coef0).
Local Notation hor := (c+(lc*(1+C0)+(lc+Q))).
Hypotheses (q0 : 0 <= Q) (c0 : 0 <= c) (cw : 0 <= C0) (dpos : 0 <= D0).
Local Notation exp := (@RealExponential.exponential R).
Local Notation log := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation r w := (exp (-w)).
Local Notation a w := (exp (m%:R*w)).
Local Notation far w := (forall y, S y -> ~ K y -> (r w)^+2 <= s y).
Local Notation at_scale := (aer_tube_values V s rho u tube F p q).
Local Notation T0 := (fun z : L => t (pos z)).
Local Notation m0 w y := ((r w)^+2 * (a w*aer_phi p (r w) (s y))).
Local Notation g w H0 := (((-2*w-log H0)^+20)^-1).
Variables (B1 J1 alpha K1 : R).
Local Notation common := (Num.max (Num.max B1 c1)
  (Num.max cost (Num.max hor (hl+2*wc)))).

(** Source for [aer_tube_scale]: blueprint ce:weights, in:new-variables,
    eq:in:smallness, and in:collar, eq:in:collarestimates. The collar
    estimate is used with the constant one and with the divergence of
    the radial field minus the dimension. *)
Definition aer_tube_scale (w A H0 E0 R0 : R) :=
  [ /\ 0 < H0, `|A| <= B1*(r w)^+2,
    aer_weighted_curvature V S s p (r w) (a w) C0 (aer_mean_field Xi) normd,
    (forall y, S y -> W y -> s y < (r w)^+2 ->
      ON (G0 y) <= Q /\ ON (G0 y-tau y) <= Q*(r w)^+2) &
    exists d e t0 B0 : R,
      [ /\ 0 <= d <= 1, d <= B1*r w, H0/(r w)^+2 <= B1*d^+2,
        real_power d J1 <= B1*(H0/(r w)^+2) &
        e+t0 <= K1*real_power d alpha ] /\
      (forall x, U x -> measure_support mu x -> t x < (r w)^+2 ->
        N (disp x) <= d*r w /\ N (disp x) <= D0*bdist x) /\
      0 <= e /\ 0 <= t0 /\
      [ /\ `|A| <= c1*(E0+(r w)^+2*H0)+e*R0,
        2*A <= E0+c1*g w H0*(E0+H0)+c1*(r w)^+2*H0+e*R0,
        mass (fun y => m0 w y * defect y) B0 &
        `|B0| <= (r w)^+2*(c*(E0+(r w)^+2*H0)+t0*R0) ] ].

(** Source for [aer_frequency_coefficient_nonnegative]: blueprint
    in:new-variables, before eq:in:exponentialerror. *)
Lemma aer_frequency_coefficient_nonnegative : 0 <= err.
Proof.
have k0 := aer_tube_curvature tube.
have wcpos : 0 <= wc.
  by rewrite /aer_trace_coefficient mulr_ge0 ?addr_ge0 ?mulr_ge0 ?sqr_ge0 ?ler0n.
have cost0 : 0 <= cost by rewrite !mulr_ge0 ?ler0n ?sqrtr_ge0.
have hq0 := addr_ge0 (mulr_ge0 (ler0n R 26) k0) (mulr_ge0 (ler0n R 4) q0).
have hl0 : 0 <= hl := addr_ge0
  (mulr_ge0 (addr_ge0 (ler0n R m) (ler0n R 6)) (mulr_ge0 (ler0n R 24) k0))
  (mulr_ge0 (addr_ge0 (mulr_ge0 (ler0n R 4) (ler0n R m)) (ler0n R 8)) hq0).
have coefpos : 0 <= coef0 by rewrite addr_ge0 ?mulr_ge0 ?ler0n.
exact (addr_ge0 (addr_ge0 (addr_ge0
  (mulr_ge0 (ler0n R 2) (addr_ge0 wcpos (mulr_ge0 (ler0n R 2) k0)))
  (mulr_ge0 (addr_ge0 (ler0n R m) hl0) coefpos))
  (mulr_ge0 (mulr_ge0 (ler0n R 4) k0) q0)) (mulr_ge0 cost0 coefpos)).
Qed.

(** Source for [aer_tube_scale_frequency]: blueprint in:frequency,
    eq:in:normalfrequency to eq:in:heightfrequency. Bound all five
    inequalities by the same two constants at a given scale. *)
Theorem aer_tube_scale_frequency (w A H0 E0 R0 M J0 : R) :
  r w <= 1 -> far w -> at_scale w A H0 E0 R0 M J0 ->
  aer_tube_scale w A H0 E0 R0 ->
  [ /\ 0 < H0, `|A| <= common*(r w)^+2 &
    exists d e t0 : R,
      [ /\ 0 <= d <= 1, d <= B1*r w, H0/(r w)^+2 <= B1*d^+2,
        real_power d J1 <= B1*(H0/(r w)^+2) &
        e+t0 <= K1*real_power d alpha ] /\
      forall C eta, common <= C -> e+t0+err*d <= eta ->
        aer_frequency_estimates m%:R C (r w) (g w H0) eta (A/H0) (E0/H0)
          (Num.sqrt (R0/H0)) (((2-m%:R)*A+M)/H0) ((J0-m%:R*H0)/H0) ].
Proof.
move=> r1 out [e0 u0 ia im [ei hi ri ji]] [h0 ma weighted grad data].
have [d [e [t0 [B0 [small [ht [ep [tp [mag signed ib collar]]]]]]]]] := data.
split=> //.
- apply: (le_trans ma (ler_wpM2r (sqr_ge0 _) _)).
  by rewrite !le_max lexx.
exists d, e, t0; split=> // C eta.
rewrite !ge_max=> /andP[/andP[_ cc] /andP[kc /andP[hc lc0]]] bound.
have r0 := real_exponential_positive laws (-w).
have a0 := ltW (real_exponential_positive laws (m%:R*w)).
have away : forall x, U x -> ~ K (P x) -> (r w)^+2 <= t x.
  move=> x ux; exact: (out (P x) (aer_tube_range tube ux)).
have [dd _ _ _ _] := small.
have g0 : 0 <= g w H0 by rewrite invr_ge0 exprn_even_ge0.
exact (@aer_frequency_estimates_on_tube R n m U V S K k W s rho u tube dist F dp
  var proper ck ks p (r w) (a w) p4 r0 away Xi tensor Z DZ D q ow kw out
  field tang zrad d Q mn high dh curv a0 r1 stationary
  (fun x ux sx tx => (ht x ux sx tx).1) grad D0 c C0 c1 t0 e (g w H0) C eta
  weighted dd q0 c0 cw tp dpos g0 (fun x ux sx tx => (ht x ux sx tx).2)
  A B0 M J0 _ _ E0 H0 R0 e0 h0 u0 ia im ib ei hi ri ji erefl erefl
  mag signed collar ep cc kc hc lc0 bound).
Qed.
End TubeScale.
