(** OpenAI (2026), Section 5. Construction of the path on the chart. *)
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
  ExcessBarrier ExcessState ExcessSetting ExcessPathPrices ExcessDomainPath.
From Federer Require Import CircularTrigonometryUP CircularTrigonometrySealed.
From Federer Require Import RealDerivativeContinuity.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessSettingSupply.
Variables (R : realType) (n m : nat).
Local Lemma five : (1:R)+4*1 <= 5.
Proof. by lra. Qed.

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

Variables (curved : bool) (j q : nat) (k kappa : R)
  (S U W : set X) (A K : set Y) (phi : E -> T) (psi : T -> E)
  (tube : @aer_nearest_tube R n m S U k) (Xi : E -> J) (D : E -> H)
  (V : set (bundle U) -> \bar R) (P : E -> H)
  (rho : set Y -> \bar R) (p0 h : R) (y : Y) (l T0 : R)
  (Z : T -> ZV) (DZ : T -> Hom T ZV).
Local Notation Z1 := (fun x => adj (Z (phi x))).
Local Notation p := (point S).
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation supp := (U `&` measure_support weight).
Local Notation laws := (@RealExponential.laws R).

Local Notation F := (fun z : bundle U => p (pt (set_val z))).
Local Notation proj f := (measure_pushforward F (measure_with_density V (real_total_integrand f))).
Local Notation nu := (measure_pushforward p weight).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r (psi @` K))).
Local Notation tilt := (coord (proj (aer_tube_tilt tube))).
Local Notation ref := (coord (proj (@aer_tube_weight R n m S U Xi D curved))).
Local Notation tot := (@aer_contact_total R Y rho tilt ref).
Local Notation unit := (@aer_base_inverse R T y l).
Local Notation dil := (@aer_base_dilation R T y l).
Local Notation push u := (measure_pushforward (unit : Y -> Y) u).
Local Notation price := ((l^+m)^-1).
Local Notation place u := (@aer_contact_placed_measure R m 0 1 price (push u)).
Local Notation tau := (place tot).
Local Notation mu := (@aer_flux_placed R m y l tot).
Local Notation back := (@aer_flux_return R m y l).
Local Notation g := (aer_height_coordinates S Z1).
Local Notation support := (psi @` K).
Local Notation patch := (cb 0 (4*1)%R).
Local Notation domain := (@aer_excess_domain R n m curved j q k kappa S U W A K
  phi psi Xi D V P rho p0 h y l T0 Z DZ).

Variables (qp : (0 < q)%N) (A0 B0 t0 C1 tc delta d1 : R)
  (Cp Cb : R -> R) (Cs ts : R).
Local Notation fixed := (@aer_excess_fixed R n m curved j q qp k kappa A0 B0 t0
  C1 tc delta d1 Cp Cb Cs ts).
Local Notation low := (A0^-1*euclidean_unit_ball_volume R m).
Local Notation top := (A0*euclidean_unit_ball_volume R m).
Local Notation cfg := (@aer_excess_configuration R n m A0 S U V P psi d0 q qp
  C1 delta Cp Cb Z1).
Local Notation listQ := ('I_q -> Z0)%type.
Local Notation Zs := (inner_metric_space hZ).
Local Notation scale := (fun u : listQ => (fun i => (l^-1 *: u i : Zs))).
Local Notation law := (@aer_excess_configuration_law R n m k A0 S U tube Xi D curved V P
  K phi psi l d0 q qp C1 delta Cp Cb Z1 rho d1).

Local Notation A1 := (dil @^-1` A).
Local Notation K1 := ((unit : Y -> Y) @` K).
Local Notation phi1 := (unit \o phi).
Local Notation psi1 := (psi \o dil).
Local Notation coord1 := (fun r : set X -> \bar R =>
  measure_pushforward (phi1 : X -> Y) (measure_restrict r (psi1 @` K1))).
Local Notation X1 := (bundle U).
Local Notation pos := (fun z : X1 => pt (set_val z)).
Local Notation base := (fun z : X1 => p (pos z)).
Local Notation plane := (fun z : X1 => (set_val z).2).
Local Notation point0 := (fun z : X1 => phi1 (base z)).
Local Notation pull := (fun w z => aer_chart_lift phi1 psi1 K1 w (base z)).
Local Notation int := (fun w b => is_measure_integral V (real_total_integrand w) b%:E).
Variables (C : E -> Hom E T) (M E0 : T -> Hom T E) (F1 : T -> Hom E T) (C2 : R).
Local Notation d := (C2*(k*(4* p0))).
Local Notation Bc := (C2*(k*4)).
Local Notation Cg := (@aer_gaussian_error_constant R m n k Bc).
Local Notation J0 := (@aer_gaussian_transition_constant R n).
Local Notation gamma := (if curved then p0+h else 0).
Local Notation sys := (aer_gaussian_chart S W A1 K1 phi1 psi1 C M E0 F1 l d).
Variables (x : Y) (f eta : Y -> line) (df : T -> Hom T R^o).
Local Notation centre := (x-shift).
Local Notation cut := (aer_chart_cutoff centre K1 1 f eta df).
Local Notation gg := (fun s => aer_local_gaussian centre s f).
Local Notation direction := (fun s => aer_gaussian_direction centre s).
Local Notation rad := (fun s z =>
  aer_radial_defect (plane z) (E0 (point0 z) (direction s (point0 z)))).
Local Notation radial := (fun s b => int (fun z => pull (gg s) z*rad s z) b).
Local Notation mass := (fun s => price*(val0 (push (coord nu)) (gg s)-
  q%:R*val0 (push (coord Ha)) (gg s))).
Local Notation tilt0 := (fun s => price*val0 (push tilt) (gg s)).
Local Notation cost := (fun s => price*val0 (push ref) (gg s)).
Local Notation ga := (fun s => @radon_value R ZZ tau
  (fun z => @aer_gaussian R YY x s m (inc z))).
Local Notation diff := (@has_real_curve_derivative R).
Variables (F0 D0 : R).
Local Notation h0 := (exp0 (-(2*F0))).
Local Notation H0 := (fun s => h0/4*(ga s+exp0 (-T0))).

Variables (Q0 s v c r N0 L0 : R) (w : Y -> line).
Local Notation C0 := (@aer_excess_scalar_price R m q k A0 B0).
Local Notation B1 := (1+(Q0+3)).
Local Notation B2 := ((B1+1)*(1+@aer_near_hit_factor R m)).
Local Notation L1 := (@aer_excess_regular_constant R 10 B2 L0).
Local Notation roof := (@aer_excess_roof R T0 F0).
Local Notation action := (@aer_contact_combination R ZZ (place (coord nu)) (place (coord Ha))
  (place tilt) (place ref) (place tilt) q%:R Q0 0).
Local Notation bg := (@aer_localisation_background R m period (exp0 (-T0)) ZZ inc tau).
Local Notation source := (fun (x : Y) (u : R) => action (fun z => G (x-inc z,u))).
Local Notation hit := (@aer_excess_contact R m period mu (exp0 (-(F0^+2))) roof w
  source h0 bg x s v).
Local Notation prices := (@aer_excess_path_prices R m n k kappa C2 D0 c r d1 N0 L0 T0 F0).
Local Notation grow := (fun (u : R -> R) t => exp0 t^+2*u (exp0 t)).
Local Notation G0 := (fun u => avg mu (x,u)).
Local Notation past := (fun t => log0 s <= t <= log0 roof).
Local Notation estimates := (fun e I z dA Z2 dZ J2 =>
  @aer_excess_estimates R (log0 s) (log0 v) (log0 roof) e T0 F0 L0 C0 Q0
    (grow mass) I Z2 dA dZ (fun t => exp0 t^+2*(price*z t)) J2 G0 tilt0 cost L1).


Variables (M3 h2 tg b beta p3 g0 C3 C4 d3 : R) (k0 : nat).
Local Notation params := (@aer_excess_constants R n m q k kappa A0 C1 Cb C2 L0
  tg b beta p3 g0 C3 M3 h2 C4 d3 k0).
Local Notation big := (@aer_excess_thresholds R n m q k A0 B0 C1 Cp ts D0 Q0 L0
  tg b p3 g0 C3 M3 h2 F0).
Local Notation setup := (fun e I z dA Z2 dZ J2 => @aer_excess_setting R n m curved j q k kappa S U W A K phi psi
  tube Xi D V P rho p0 h y l T0 Z DZ qp A0 B0 t0 C1 tc delta d1 Cp Cb Cs ts
  C M E0 F1 C2 x f eta df F0 D0 Q0 s v L0 e I z dA Z2 dZ J2 M3 h2
  tg b beta p3 g0 C3 C4 d3 k0).

(** Source for [aer_excess_setting_supply]: blueprint ex:envelope
    and ex:bands. The estimates at the two ends of the
    path follow from the same horizontal identity. *)
Theorem aer_excess_setting_supply :
    (0 < m <= n)%N -> (2 <= j)%N -> 0 <= k -> (curved = false -> k = 0) ->
    0 < kappa -> domain -> sys -> cut -> fixed -> prices -> params -> big ->
    @aer_excess_log_source R m B1 c N0 -> @aer_excess_log_path R B2 C0 L0 ->
    0 < r -> @aer_excess_periodic_bound R m r ->
    Cs <= Q0 -> 1 <= C2 -> 0 <= D0 -> 1 <= L0 -> 1 <= L1 ->
    is_measure tau -> is_radon_measure tau -> (tau setT <= (exp0 (-T0))%:E)%E ->
    mdist mid x <= 1 -> mdist (0 : Y) centre <= 1 ->
    (forall z, ~ patch z -> f z = 0 /\ eta z = 0) ->
    (forall z, mdist centre z <= 1 -> f z = 1) ->
    (forall z, cb 0 2 z -> f z = 1) ->
    (forall z, eta z <= D0) ->
    hit -> (forall z, s <= z <= 2*roof -> G0 z <= exp0 (-(F0^+2))) ->
    exists e I z dA Z2 dZ J2, setup e I z dA Z2 dZ J2.
Proof.
move=> md jp kn flat kp geom chart cutoff constants price0 law0 size0
  source0 path0 rp period0 order c2 dn l1 l1' mt rt budget near1 centred
  off on inner0 eta0 active avg0.
have q1 := le_trans (aer_excess_fixed_cost constants) order.
destruct (@aer_excess_domain_path R n m curved j q k kappa S U W A K phi psi
  tube Xi D V P rho p0 h y l T0 Z DZ qp A0 B0 t0 C1 tc delta d1 Cp Cb Cs ts
  C M E0 F1 C2 x f eta df F0 D0 Q0 s v c r N0 L0 w
  md jp kn flat kp geom chart cutoff constants price0 source0 path0 rp period0
  q1 c2 dn mt rt budget near1 off on eta0 active avg0)
  as [src [e [I [z [dA [Z2 [dZ [J2 [radial0 account]]]]]]]]].
have [t1 large logT _ _] := aer_excess_prices_levels price0.
have [_ short _ _] := aer_excess_prices_roof price0.
have [_ wide _ _] := aer_excess_prices_chart price0.
have [_ _ _ _ small] := aer_excess_prices_cells price0.
have away y0 (far : 5 < mdist centre y0) : f y0 = 0.
  have out : ~ patch y0.
    move=> hy.
    have hi : mdist (0 : Y) y0 <= 4*1 := hy.
    have mid0 : mdist centre (0 : Y) <= 1 by rewrite metric_sym.
    have bound := le_trans (metric_triangle centre (0 : Y) y0) (lerD mid0 hi).
    have le : (1:R)+4*1 <= 5 := five.
    by have := lt_le_trans far (le_trans bound le); rewrite ltxx.
  exact (off y0 out).1.
have f4 := le_trans (ltac:(by rewrite ler_nat) : (4:R) <= 20) large.
exists e,I,z,dA,Z2,dZ,J2; constructor.
- by split=> //; exact (andP md).2.
- by split.
- by split.
- by split.
- by split.
- exact (conj wide small).
- constructor=> //.
  + exact (aer_excess_estimates_run account).
  + exact active.2.1.
  + exact active.2.2.1.
  exact (ltW t1).
- exact account.
- exact radial0.
exact src.
Qed.
End ExcessSettingSupply.
