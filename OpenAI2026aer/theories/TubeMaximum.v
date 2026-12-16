(** OpenAI (2026), Proposition 8.4.
    Estimate the height at one fourth the radius by the
    mass above the region of influence. *)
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
From OpenAI2026aer Require Import InfluenceHeight SelectedMaximum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TubeMaximum.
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
Local Notation base_disk t0 := (S `&` [set y | s y < t0^+2]).
Local Notation influence := ((base @^-1` region) `|` (~` measure_support V)).
Local Notation lo := ((7/16:R)^+p).
Local Notation coef1 L0 := (((2+C0)*(1+L0)+L0)/lo).
Local Notation energy := (aer_unweighted_energy V s tube Xi D).
Local Notation len := (fun z : L => N (dz z)).
Local Notation l := (1/4:R).
Local Notation proj t0 := (nu (base_disk t0 `&` region)).
Hypothesis off : forall x, U x -> measure_support mu x -> ~ region (P x) -> x = P x.

(** Source for [aer_tube_influence_height]: blueprint in:finish,
    eq:in:highermoment and eq:in:influencemass. Apply the integral
    estimate to the actual normal projection factor. *)
Lemma aer_tube_influence_height (w A H0 E0 R0 M J0 c0' e : R) :
  at_scale w A H0 E0 R0 M J0 -> 0 < c0' ->
  (proj (r w) <= (e*(r w)^+m)%:E)%E ->
  (forall x, U x -> measure_support mu x -> t x < (r w)^+2 ->
    (N (disp x))^+2 <= c0') ->
  H0 <= 2 * p%:R*c0'*e.
Proof.
move=> [_ _ _ _ [_ hi _ _]] cp mass0 sup0.
have p2 := leq_trans (erefl true : (2 <= 4)%N) p4.
have rp : 0 < r w := real_exponential_positive laws _.
have ap : 0 < a w := real_exponential_positive laws _.
have norm : a w*(r w)^+m = 1.
  have same := aer_exponential_radius_power m rp.
  rewrite (real_logarithm_exponential laws) opprK in same.
  by rewrite same mulVf ?(gt_eqF (exprn_gt0 m rp)).
have t0 z : 0 <= T0 z.
  by rewrite /= (aer_distance_square dist (aer_tube_range tube (set_valP z))
    (aer_distance_domain dist (set_valP z))) sqr_ge0.
have hb z : 0 <= h z <= 1 := aer_radial_factor_bounds _ _.
have outside z : ~ influence z -> len z = 0.
  move=> miss; have sz : measure_support V z by apply: contrapT=> nz; apply: miss; right.
  have [uz sx] := aer_bundle_support var sz.
  have absent : ~ region (base z) by move=> hit; apply: miss; left.
  have same := @off _ uz sx absent.
  by rewrite /= /disp -same subrr inner_norm0.
rewrite -(@aer_influence_projection R n m U V S k s tube var region (r w)) in mass0.
apply: (@aer_influence_height R L V var.1 m p (a w) (r w) T0 len h rp ap norm
  t0 hb influence e c0' H0 p2 cp mass0 _ outside hi).
apply: (@measure_almost_everywhere_mono R L V var.1 (measure_support V)
  _ _ (radon_support_complement_null var.1 var.2))=> z sz iz.
have [uz sx] := aer_bundle_support var sz.
exact (sup0 _ uz sx iz).
Qed.

(** Source for [aer_tube_maximum_exclusion]: blueprint in:finish,
    eq:in:selectedenergy to eq:in:influencemass. At the selected
    radii the unweighted energy controls the maximum on the
    inner ball. The projected mass of the region on which the
    height may be positive has density zero. *)
Theorem aer_tube_maximum_exclusion :
  (forall e, 0 < e -> exists delta, 0 < delta /\ forall y, 0 < y <= delta ->
    (proj y <= (e*y^+m)%:E)%E) ->
  (forall L0, 0 < L0 -> exists d C, 0 < d /\ 0 < C /\
    forall y H0, 0 < y <= d -> 0 < H0 -> energy y H0 L0 ->
    forall x, U x -> measure_support mu x -> t x < (l*y)^+2 ->
      (N (disp x))^+2 <= C*H0) -> False.
Proof.
move=> density maximum.
have [I [J2 [A [E0 [R0 [M [J0 [C [mom values inward]]]]]]]]] :=
  aer_tube_inward dist dp var proper ck ks p4 tensor ow kw field tang zrad
    mn high dh curv stationary q0 c0 cw dpos start bpos jpos alph kpos out bounds.
pose H0 := size I.
have l01 : 0 < l < 1 by apply/andP; split; lra.
apply: (aer_selected_maximum inward l01).
move=> B0 e ep.
pose U0 := 1+`|B0|.
have up : 0 < U0 by rewrite /U0 ltr_wpDr ?normr_ge0.
have wp : 0 < lo by rewrite exprn_gt0 ?divr_gt0 ?ltr0n.
have costp : 0 < coef1 U0.
  by rewrite divr_gt0 // addr_gt0 // mulr_gt0 ?ltr_wpDr ?ltr0n //; exact (ltW up).
have [d [D1 [dp1 [D1p big]]]] := maximum _ costp.
pose c2 := 2 * p%:R*D1.
have pp : 0 < (p%:R:R) by rewrite ltr0n; exact: (leq_trans (erefl true : (0 < 4)%N) p4).
have c2p : 0 < c2 := mulr_gt0 (mulr_gt0 (ltr0n R 2) pp) D1p.
have [b [bp small]] := density _ (divr_gt0 ep c2p).
exists (Num.min (r a0) (Num.min d b)).
split; first by rewrite !lt_min (real_exponential_positive laws) dp1 bp.
move=> y; rewrite !le_min=> /andP[yp /andP[ya /andP[yd yb]]] bound.
have lp := mulr_gt0 (andP l01).1 yp.
have ly := ler_piMl (ltW yp) (ltW (andP l01).2).
have aw := ya; rewrite (aer_inward_radius _ yp) in aw.
have aw' := le_trans ly ya; rewrite (aer_inward_radius _ lp) in aw'.
have val := values _ aw.
have h0 := aer_inward_height inward aw.
have geom := @bounds _ _ _ _ _ _ _ aw val.
rewrite ler_pdivrMr // in bound.
have bm : B0 <= U0 by rewrite /U0; exact (le_trans (ler_norm _) (ler_wpDl ler01 (lexx _))).
have en := aer_tube_selected_energy dist dp var proper ck ks p4 tensor high dh cw
  (le_trans start aw) (out aw) val geom (le_trans bound (ler_wpM2r (ltW h0) bm)).
rewrite opprK (real_exponential_logarithm laws yp) in en.
have cap := big _ _ (andb_true_intro (conj yp yd)) h0 en.
have proj0 := small _ (andb_true_intro (conj lp (le_trans ly yb))).
have high0 : r (-log (l*y)) = l*y by rewrite opprK (real_exponential_logarithm laws lp).
rewrite -high0 in cap proj0.
have upper := aer_tube_influence_height (values _ aw') (mulr_gt0 D1p h0) proj0 cap.
apply: (le_trans upper).
by rewrite (mulrA (2 * p%:R) D1) -/c2 (mulrAC c2) (mulrC c2) divfK // gt_eqF.
Qed.
End TubeMaximum.
