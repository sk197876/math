(** OpenAI (2026), Proposition 8.4, blueprint in:finish.
    The budget for the local estimates on selected balls. *)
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
From OpenAI2026aer Require Import TubeScale.
From Federer Require Import MeasureRestriction.
From OpenAI2026aer Require Import TubeInward InnerTube InfluenceMass
  InwardRadii PositiveHeight.
From Federer Require Import MeasureDensity.
From OpenAI2026aer Require Import TubePositive TubeSelectedEnergy HeightScale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SelectedBudget.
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

Variable qN : nat.
Local Notation q := (qN%:R:R).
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
Local Notation scale := (aer_tube_scale V S W s rho p Xi DZ D q Q D0 c C0 c1
  B1 J1 alpha K1).
Variable a0 : R.
Hypotheses (start : 0 <= a0) (bpos : 0 < B1) (jpos : 0 < J1)
  (alph : 0 < alpha <= 1) (kpos : 0 <= K1)
  (out : forall w, a0 <= w -> far w)
  (bounds : forall w A H0 E0 R0 M J0, a0 <= w -> at_scale w A H0 E0 R0 M J0 ->
    scale w A H0 E0 R0).
Local Notation disk := (base @^-1` K).
Local Notation z0 := (aer_restricted_real disk (fun z : L => N (dz z))).
Local Notation h := (fun z : L => aer_radial_factor (inc z).2 (v (pos z))).
Local Notation fixed := (fun z => 2 * p%:R*(z0 z)^+2*h z).
Local Notation size I := (aer_normalised_moment m%:R I).
Local Notation eta C H0 := (fun w => C*exp (-(alpha/J1*aer_inward_log H0 w))).
Variable region : set X.
Variables (l beta : R).
Local Notation base_disk t0 := (S `&` [set y | s y < t0^+2]).
Local Notation volume := (fun t0 : R => Ha (base_disk (l*t0) `&` region)).
Local Notation influence := ((base @^-1` region) `|` (~` measure_support V)).
Local Notation inner := (aer_inner_bounds V S s region qN l beta).
Local Notation lo := ((7/16:R)^+p).
Local Notation coef1 L0 := (((2+C0)*(1+L0)+L0)/lo).
Local Notation energy := (aer_unweighted_energy V s tube Xi D).

(** Source for [aer_tube_relative_height]: blueprint in:finish,
    after eq:in:heightlower. The relative height is as small as
    desired on all sufficiently small balls. *)
Lemma aer_tube_relative_height (eps : R) :
  0 < eps -> exists b, forall w A H0 E0 R0, b <= w ->
    scale w A H0 E0 R0 -> H0/(r w)^+2 <= eps.
Proof.
move=> ep.
pose C := B1*B1^+2.
have cp : 0 < C by rewrite /C mulr_gt0 ?exprn_gt0.
have rpos := divr_gt0 ep cp.
exists (Num.max 0 (-log (eps/C))).
move=> w A H0 E0 R0; rewrite ge_max=> /andP[w0 we].
move=> geom.
destruct geom as [pos mag weighted grad data].
destruct data as [d [e [t0 [B0 [control rest]]]]].
destruct control as [dd dr hi low bound].
have r0 := real_exponential_positive laws (-w).
have r1 : r w <= 1 by rewrite -(real_exponential_zero laws) real_exponential_order oppr_le0.
have re : r w <= eps/C.
  by rewrite -[leRHS](real_exponential_logarithm laws rpos) real_exponential_order lerNl.
apply: (le_trans hi).
have le := lerXn2r 2 (andP dd).1 (le_trans (andP dd).1 dr) dr.
apply: (le_trans (ler_wpM2l (ltW bpos) le)).
rewrite exprMn mulrA -/C mulrC -ler_pdivlMr //.
by rewrite expr2; exact (le_trans (ler_piMl (ltW r0) r1) re).
Qed.

(** Source for [aer_comparison_from_inner_energy]: blueprint in:finish,
    eq:in:selectedenergy to eq:in:influencemass. Fix the constants
    for the local estimates before reducing the radius. *)
Theorem aer_comparison_from_inner_energy :
  (forall L0, 0 < L0 -> exists C d eps, [ /\ 0 < C, 0 < d, 0 < eps &
    forall r0 H0, 0 < r0 <= d -> 0 < H0 -> H0/r0^+2 <= eps ->
      energy r0 H0 L0 -> inner r0 H0 C ]) ->
  aer_selected_comparison V s rho u tube F p qN region l beta.
Proof.
move=> local B0.
pose M := 1+`|B0|.
have mp : 0 < M by rewrite /M ltr_wpDr ?normr_ge0.
have m0 := ltW mp.
have wp : 0 < lo by rewrite exprn_gt0 ?divr_gt0 ?ltr0n.
have costp : 0 < coef1 M.
  by rewrite divr_gt0 // addr_gt0 // mulr_gt0 ?ltr_wpDr ?ltr0n.
have [C [d [eps [cp dp0 ep estimate]]]] := local _ costp.
have [b small] := aer_tube_relative_height ep.
exists C, (Num.max a0 (Num.max b (-log d))); split=> //.
move=> w A H0 E0 R0 M0 J0; rewrite !ge_max=> /andP[aw /andP[bw dw]] val _ bound.
have geom := @bounds w A H0 E0 R0 M0 J0 aw val.
pose proof geom as proof.
destruct proof as [h0 mag weighted grad data].
have rd : 0 < r w <= d.
  rewrite (real_exponential_positive laws) /=.
  by rewrite -[leRHS](real_exponential_logarithm laws dp0) real_exponential_order lerNl.
apply: (estimate _ _ rd h0 (small _ _ _ _ _ bw geom)).
have bm : B0 <= M by rewrite /M; exact (le_trans (ler_norm _) (ler_wpDl ler01 (lexx _))).
exact (aer_tube_selected_energy dist dp var proper ck ks p4 tensor high dh cw
  (le_trans start aw) (out aw) val geom (le_trans bound (ler_wpM2r (ltW h0) bm))).
Qed.

End SelectedBudget.
