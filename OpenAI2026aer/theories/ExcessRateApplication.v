(** OpenAI (2026), Section 5. The path from a physical contact. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact
  TangentConeUP MeasureUP MeasureIntegralUP MeasurePushforward MeasureRestriction
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic MeasureSupport.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalVarifoldOpenRestriction.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral ReferenceWeight
  SelectionChart ChartPullback CoordinateGradient MassExcess InwardSignedWeight
  InwardSignedEstimate InwardHigher ChartVariation.
From Federer Require Import EuclideanRectangularAdjoint NormalConeUP InnerConvex CoveringFamilyUP.

From OpenAI2026aer Require Import InwardSignedCentre ContactInterior
  ContactCombination ContactFarHeight InwardSignedWeight NearHitRates
  SeparationGroups SeparationScale HeightCoordinates ConfigurationFibre.
From Federer Require Import MetricClosedBalls RealExponentialUP RealExponentialSealed
  RealPower.
From mathcomp Require Import finmap cardinality.

From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From Federer Require Import RealMetricBackground StieltjesDistributionFunction.
From OpenAI2026aer Require Import BaseDilation ContactPlacement ContactWeight
  ContactGaussian ContactHeatKernel ContactBorelSource ContactTransfer
  GaussianCutoff ExcessWitness ExcessRun ExcessPath
  ExcessOutput FluxPlacement ContactCell ContactMeasure LocalisationBackground
  ExcessLocal ExcessParameters SignedExcessRates BandChoice TotalVariation.
From Federer Require Import CompactMetricSubset TopologicalProductMaps
  RadonMeasureUP DaniellIntegralUP CompactSupportFunctionUP.
From Federer Require Import RealExponentialLaws.
From OpenAI2026aer Require Import SeparationGeometry ChartCoordinates SelectionLaws.
From Federer Require Import RealCurveDerivativeUP.
From OpenAI2026aer Require Import ExcessDomain ExcessDomainLaws
  SeparationCoordinateTransport MassVariation GaussianCoordinates GaussianField
  GaussianDivergence GaussianProbes GaussianKernel RadialProjection CompactPatchTest
  GaussianBalance GaussianIdentity ExcessGaussian ExcessUnitLoss ExcessHorizontalPrice.
From Federer Require Import EuclideanBallVolume.
From OpenAI2026aer Require Import ExcessConfigurationLaw ExcessFixed
  ExcessDomainScalar ExcessEstimates ExcessUnitScalar ExcessLogSource ExcessLogPath
  ExcessRegularTime ExcessScalarUse ExcessBank ExcessFar ExcessAdjusted
  ExcessWindow ExcessListPair ExcessMotion ExcessConfigurationScale
  ExcessConfigurationSeries ExcessConfigurationFrame ExcessLogIntegral
  ExcessFuture ContactNodeMass NearHitGaussian ListMatching ExcessConstants
  ExcessThresholds ExcessTimeCosts ExcessPast ExcessCharges ExcessDomainMoment
  ExcessDomainTail ExcessVerticalUse ExcessDomainInitial ExcessCoverTolerance
  ExcessRegion ExcessRegionKernel ExcessDomainFibre ExcessMovingLists
  HeightAction ExcessWells ExcessGeometricTotal ExcessWellBody NormalList ExcessBandPrices
  ExcessGainRun ExcessInitialState ExcessBandCap ExcessInitialCoefficient
  ExcessBarrier ExcessState ExcessSetting ExcessPathPrices ExcessDomainPath
  ExcessHorizontal ExcessInnerCutoff HorizontalScaling ExcessApplication
  ExcessSettingSupply ExcessSettingResult.
From Federer Require Import CircularTrigonometryUP CircularTrigonometrySealed.
From Federer Require Import RealDerivativeContinuity.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessRateApplication.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation HN := (inner_metric_space
  (hom_inner_productP hB hB (@coordinate_basisP R n))).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation NT := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation Jac := (@euclidean_linear_jacobian R m n m).
Local Notation Z0 := (R_n R (n-m)%N).
Local Notation hZ := (@euclidean_inner_productP R (n-m)%N).
Local Notation BZ := (@euclidean_inner_product R (n-m)%N).
Local Notation NZ := (inner_norm hZ).
Local Notation ZV := (Hom Z0 E).
Local Notation oz := (@euclidean_operator_norm R (n-m)%N n).
Local Notation gz := (@euclidean_operator_norm_is_norm R (n-m)%N n).
Local Notation adj := (@euclidean_rectangular_adjoint R (n-m)%N n).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).
Local Notation cls := (@aer_inward_derivatives R T E NT N GT GN).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation ob := (@metric_open_ball R Y).
Local Notation exp0 := (@RealExponential.exponential R).
Local Notation pow := (@real_power R).
Local Notation log0 := (@RealExponential.logarithm R).
Local Notation mid := (@aer_contact_midpoint R m (16*1)).
Local Notation shift := (@aer_contact_displacement R m 0 1).
Local Notation avg := (@aer_contact_average R m (@aer_contact_gaussian R m (16*1))).
Local Notation val0 := (@radon_value R Y).
Local Notation d0 := (n-m)%N.

Local Notation period := (16*1:R).
Local Notation cell := (@aer_contact_cube R m period).
Local Notation YY := [the metricType R of Y].
Local Notation ZZ := [the metricType R of (@metric_subset R YY cell)].
Local Notation inc := (fun z : ZZ => (val z : Y)).
Local Notation G := (@aer_contact_gaussian R m period).

Variables (curved : bool) (j Q : nat) (k kappa : R).
Local Notation q := Q.+1.
Variables (qp : (0 < q)%N) (A0 B0 t0 C1 tc delta d1 : R)
  (Cp Cb : R -> R) (Cs ts : R).
Local Notation fixed := (@aer_excess_fixed R n m curved j q qp k kappa A0 B0 t0
  C1 tc delta d1 Cp Cb Cs ts).
Variables (Q0 C2 c N0 L0 : R).
Local Notation C0 := (@aer_excess_scalar_price R m q k A0 B0).
Local Notation B1 := (1+(Q0+3)).
Local Notation B2 := ((B1+1)*(1+@aer_near_hit_factor R m)).
Local Notation L1 := (@aer_excess_regular_constant R 10 B2 L0).
Variables (M3 h2 tg b beta p3 g0 C3 C4 d3 : R) (k0 : nat).
Local Notation params := (@aer_excess_constants R n m q k kappa A0 C1 Cb C2 L0
  tg b beta p3 g0 C3 M3 h2 C4 d3 k0).
Local Notation N3 := (k0+k0).+1.
Local Notation c4 := (4^+Q*N3%:R : R).
Local Notation patch := (cb 0 (4*1)%R).
Local Notation rate := (@aer_signed_rate R q).

(** Source for [aer_excess_rate_application]: blueprint
    ex:new-path and ex:bands. The starting level is
    independent of the contact, the partition into
    bands and the inherited chart. *)
Theorem aer_excess_rate_application :
    (0 < m <= n)%N -> (2 <= j)%N -> 0 <= k -> (curved = false -> k = 0) ->
    0 < kappa -> fixed -> params ->
    0 < c -> @aer_excess_log_source R m B1 c N0 -> @aer_excess_log_path R B2 C0 L0 ->
    Cs <= Q0 -> 1 <= C2 -> @aer_excess_horizontal R n m C2 -> 1 <= L0 -> 1 <= L1 ->
    forall eps, 0 < eps <= 1/80 -> exists t1, 1 < t1 /\
      @aer_excess_application R n m curved j q k kappa Q0 L1 C0 (1/4) L0 c4 N3 eps t1.
Proof.
move=> md jp kn flat kp constants law0 cp source0 path0 order c2 charts l1 l1'.
have [_ dp _ _] := aer_excess_fixed_size constants.
have [gp _ _ _] := aer_excess_constants_decay law0.
have [r [rp period0]] := @aer_excess_periodic_bound_exists R m.
have [D0 [positive cut]] := @aer_excess_inner_cutoff R m.
have [t1 [large0 first]] :=
  @aer_excess_path_prices_large R m n k kappa C2 D0 c r d1 N0 L0 q qp kp cp dp.
have [t2 [_ second]] := @aer_excess_thresholds_exist R n m q k A0 B0 C1 Cp ts
  D0 Q0 L0 tg b p3 g0 C3 M3 h2 qp gp.
move=> eps /andP[ep es].
have e1 : 0 < eps <= 1.
  apply/andP; split=> //; apply: (le_trans es).
  by rewrite ler_pdivrMr ?ltr0n // mul1r ler1n.
exists (Num.max t1 t2); split; first by apply: (lt_le_trans large0); rewrite le_max lexx.
rewrite /aer_excess_application.
move=> S U W A K phi psi tube Xi D V P rho p0 h y l T0 Z DZ B4 w x s v
  sub0 geo chart ow oa convex image ck ka outer narrow reg high ref0
  gauge der normal iso connection var hn height lp unit0 parent room.
rewrite ge_max=> /andP[tt1 tt2] tiny.
move=> _ mt rt budget _ _ active near1 avg0 bands single.
pose F0 := rate T0.
pose unit := @aer_base_inverse R T y l.
have geom : @aer_excess_domain R n m curved j q k kappa S U W A K phi psi
    Xi D V P rho p0 h y l T0 Z DZ by constructor.
destruct (charts curved j q k kappa S U W A K phi psi tube Xi D V P rho p0 h y l
  T0 Z DZ jp kn geom) as [C [M [E0 [F1 sys]]]].
have inside : patch `<=` (unit : Y -> Y) @` K.
  have cover : (@aer_base_dilation R T y l) @` patch `<=` K.
    by rewrite mulr1 (@aer_horizontal_outer R m y l lp).
  move=> z hz; exists (@aer_base_dilation R T y l z).
  - by apply: cover; exists z.
  exact (@aer_base_dilationK R T y l lp z).
destruct (cut x _ near1 inside) as [centred [f [eta [df [test on inner0 off cap0]]]]].
destruct (@aer_excess_setting_supply R n m curved j q k kappa S U W A K phi psi
  tube Xi D V P rho p0 h y l T0 Z DZ qp A0 B0 t0 C1 tc delta d1 Cp Cb Cs ts
  C M E0 F1 C2 x f eta df F0 D0 Q0 s v c r N0 L0 w
  M3 h2 tg b beta p3 g0 C3 C4 d3 k0 md jp kn flat kp geom sys test constants
  (first T0 tt1) law0 (second T0 tt2) source0 path0 rp period0 order c2 (ltW positive)
  l1 l1' mt rt budget near1 centred off on inner0 cap0 active avg0)
  as [e [I [z [dA [Z2 [dZ [J2 result]]]]]]].

exact (@aer_excess_setting_result R n m curved j Q k kappa S U W A K phi psi
  tube Xi D V P rho p0 h y l T0 Z DZ qp A0 B0 t0 C1 tc delta d1 Cp Cb Cs ts
  C M E0 F1 C2 x f eta df D0 Q0 s v L0 e I z dA Z2 dZ J2 M3 h2
  tg b beta p3 g0 C3 C4 d3 k0 result
  B4 eps bands single e1).
Qed.
End ExcessRateApplication.
