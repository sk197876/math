(** OpenAI (2026), Section 5. Completing the path on the selected band. *)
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
  ExcessBarrier ExcessState ExcessSetting ExcessSettingLaws ExcessSettingGain
  ExcessWellsStart ExcessInitialComparison ExcessSettingInitial ExcessSettingCover
  ExcessSettingCurrent ExcessSettingStart ExcessBands.
From Federer Require Import CircularTrigonometryUP CircularTrigonometrySealed.
From Federer Require Import RealDerivativeContinuity.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessSettingResult.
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

Variables (curved : bool) (j Q : nat) (k kappa : R)
  (S U W : set X) (A K : set Y) (phi : E -> T) (psi : T -> E)
  (tube : @aer_nearest_tube R n m S U k) (Xi : E -> J) (D : E -> H)
  (V : set (bundle U) -> \bar R) (P : E -> H)
  (rho : set Y -> \bar R) (p0 h : R) (y : Y) (l T0 : R)
  (Z : T -> ZV) (DZ : T -> Hom T ZV).
Local Notation q := Q.+1.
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
Variables (D0 : R).
Local Notation F0 := (@aer_signed_rate R q T0).
Local Notation h0 := (exp0 (-(2*F0))).
Local Notation H0 := (fun s => h0/4*(ga s+exp0 (-T0))).

Variables (Q0 s v L0 : R).
Local Notation C0 := (@aer_excess_scalar_price R m q k A0 B0).
Local Notation B1 := (1+(Q0+3)).
Local Notation B2 := ((B1+1)*(1+@aer_near_hit_factor R m)).
Local Notation L1 := (@aer_excess_regular_constant R 10 B2 L0).
Local Notation roof := (@aer_excess_roof R T0 F0).
Local Notation grow := (fun (u : R -> R) t => exp0 t^+2*u (exp0 t)).
Local Notation G0 := (fun u => avg mu (x,u)).
Local Notation past := (fun t => log0 s <= t <= log0 roof).
Local Notation estimates := (fun e I z dA Z2 dZ J2 =>
  @aer_excess_estimates R (log0 s) (log0 v) (log0 roof) e T0 F0 L0 C0 Q0
    (grow mass) I Z2 dA dZ (fun t => exp0 t^+2*(price*z t)) J2 G0 tilt0 cost L1).

Variables (e : R) (I z dA Z2 dZ J2 : line -> line).
Local Notation a0 := (F0^+2).
Local Notation level := (fun t => 2*t-log0 (I t)).
Local Notation path := (fun t => log0 v <= t <= e).
Local Notation B3 := (L0*pow 2 (10-2)).
Local Notation gain := (fun a => 1/4*@aer_far_coefficient R a).
Local Notation adjust := (@aer_excess_adjusted R).
Local Notation da := (fun a => exp0 (-adjust a)).
Local Notation band := (fun a t => l*(2*a*exp0 t)).
Local Notation rad0 := (fun a t => l*(32*a*exp0 t)).
Local Notation thresh := (fun a t => rad0 a t*
  (exp0 (6*aer_separation_scale q.-1 (adjust a))*Num.sqrt (da a))).
Local Notation far := (fun u r0 => @aer_contact_far_measure R n m k S U tube V K phi psi
  d0 Z1 q qp u r0).
Local Notation tr := (fun u r0 t => exp0 t^+2*(price*val0 (push (far u r0)) (gg (exp0 t)))).
Local Notation split0 := (fun u a t =>
  exists label, @aer_separated_groups R d0 q u label (thresh a t)).
Local Notation paid := (fun a t =>
  [ /\ 2*(32*a*exp0 t) <= 1, 0 < rad0 a t <= l, cb (back x) (4*rad0 a t) `<=` K &
    (tot (cb (back x) (4*rad0 a t)) <= (da a*(rad0 a t)^+m)%:E)%E ]).
Local Notation data := (estimates e I z dA Z2 dZ J2).
Local Notation debt := (fun t => ((level t)^+20)^-1*I t).
Local Notation cap := (fun a t => exp0 t^+2*((a^+24)^-1*exp0 (-a))).
Local Notation clock0 := (@aer_excess_clock R T0 F0 L0 G0 s v roof e (grow mass) I).
Local Notation window := (@aer_excess_window R T0 F0 L0 G0).
Local Notation lower := (log0 v).
Local Notation recent := (fun t => log0 s <= t <= lower).
Variables (M3 h2 : R).
Local Notation rate := (fun t => M3*exp0 (-level t)).
Local Notation tol := (fun t => C1*(l*exp0 t)*Num.sqrt (rate t)).
Local Notation items := (fun (u : listQ) => [set z : Zs | exists i, z = scale u i]).
Local Notation inner := (fun (u : R -> listQ) => forall t, path t ->
  cfg (back x) (l*exp0 t) (rate t) (u t)).
Local Notation diff0 := (fun a t => 8*C1*a^+9*Num.sqrt (exp0 t^+2*exp0 (-a))).
Local Notation high := (fun (u : R -> listQ) => forall t, path t ->
  forall a, a0 <= a <= level t ->
    paid a t /\ exists w, cfg (back x) (band a t) (da a) w /\
      aer_matches (scale (u t)) (scale w) (diff0 a t)).
Local Notation G1 := (@aer_excess_configuration_cost R m L0).
Local Notation body := (grow mass).
Local Notation fin := (@aer_contact_finite_measure R YY mu).

Local Notation Lm := (q%:R*2^+m : R).
Local Notation area := (fun s => price*val0 (push (coord nu)) (gg s)).
Local Notation scaled := (fun x => (l^-1 *: g x : Zs)).
Local Notation funct := (@aer_height_action R [the topologicalType of X1]
  [the topologicalType of Zs] V).
Local Notation moment := (fun R0 L => @aer_excess_moment R d0 R0 L).
Local Notation curve := (fun L u => price*
  funct (pull (gg u)) (fun z => scaled (pos z)) (moment u L)).
Local Notation mom := (fun L t => curve L (exp0 t)).
Variables (tg b beta p3 g0 C3 C4 d3 : R) (k0 : nat).
Local Notation params := (@aer_excess_constants R n m q k kappa A0 C1 Cb C2 L0
  tg b beta p3 g0 C3 M3 h2 C4 d3 k0).
Local Notation big := (@aer_excess_thresholds R n m q k A0 B0 C1 Cp ts D0 Q0 L0
  tg b p3 g0 C3 M3 h2 F0).
Local Notation A3 := ((D0+1)*(Lm+B3+1)).
Local Notation K3 := (@aer_excess_geometric_constant R n).
Local Notation H3 := (17+12*n%:R+m%:R : R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation Jm := (pow (2*pi) (-(m%:R/2))).
Local Notation Hm := (Jm*exp0 (-(9/2))).
Local Notation H2 := (low*Hm).
Local Notation P2 := ((2:R)*64^+m).
Local Notation R3 := (fun t => exp0 t^+2*(price*z t)).
Local Notation D3 := (grow tilt0).
Local Notation Y3 := (grow cost).
Local Notation N3 := (k0+k0).+1.
Local Notation min0 := (32*(L1+1)).
Local Notation history := (@aer_excess_history R F0 L0 C0 s v mass tilt0 cost I Z2 dZ).
Local Notation scalar := (forall u, s <= u -> 2*T0*u <= roof ->
  G0 u <= C0*(tilt0 u+cost u)+exp0 (-T0)/2).
Local Notation witness := (fun t => @aer_excess_flux_witness R m n S U K1 phi1 psi1 k tube V
  d0 l centre (exp0 t) price f g).
Local Notation well := (fun (L : seq Z0) => (0 < size L <= q)%N).
Local Notation multi := (fun (L : seq Z0) => (1 < size L)%N).
Local Notation proj0 := (psi1 @` K1).
Local Notation dist0 := (fun z => mdist centre (phi1 (p z))).
Local Notation dist := (fun u z => aer_list_distance qp u (g z)).
Local Notation near0 := (fun L t a z0 =>
  @aer_excess_near_well R d0 (exp0 t) L ((a^+20)^-1) (scaled z0)).
Local Notation est := (fun L t a u r0 => forall z0, supp z0 -> proj0 (p z0) ->
  dist0 z0 <= a*exp0 t ->
  moment (exp0 t) L (scaled z0) <= exp0 (-(g0*a))*exp0 t^+2 /\
  (near0 L t a z0 \/ (multi L /\ r0 < dist u z0))).
Local Notation local0 := (fun a t => exp0 t^+2*exp0 (-a)).
Local Notation amount := (fun a t => (a^+20)^-1*local0 a t).
Local Notation transition := (fun L t u r0 => exp0 t^+2*
  (price*(if multi L then val0 (push (far u r0)) (gg (exp0 t)) else 0))).

Local Notation setup := (@aer_excess_setting R n m curved j q k kappa S U W A K phi psi
  tube Xi D V P rho p0 h y l T0 Z DZ qp A0 B0 t0 C1 tc delta d1 Cp Cb Cs ts
  C M E0 F1 C2 x f eta df F0 D0 Q0 s v L0 e I z dA Z2 dZ J2 M3 h2
  tg b beta p3 g0 C3 C4 d3 k0).
Hypothesis prepared : setup.
Local Notation clock := (aer_excess_setting_clock prepared).
Local Notation account := (aer_excess_setting_data prepared).
Local Notation run := (aer_excess_clock_run clock).
Local Notation bank := (aer_excess_estimates_balance account).
Local Notation env := (aer_excess_run_envelope run).
Local Notation end0 := (aer_excess_run_value run).
Local Notation logT := (aer_excess_clock_gap clock).
Local Notation tp := (lt_le_trans ltr01 (aer_excess_clock_terminal clock)).
Local Notation l1 := (aer_excess_clock_size clock).
Local Notation wide := ((aer_excess_setting_small prepared).1).
Local Notation small := ((aer_excess_setting_small prepared).2).
Local Notation src := (aer_excess_setting_scalar prepared).

Local Notation fp := (aer_excess_clock_initial clock).
Local Notation f1 := (le_trans (ler1n R 4) fp).
Local Notation a1 := (exprn_ege1 2 f1).

Variables (B4 : nat -> R) (eps : R).
Local Notation c4 := (4^+Q*N3%:R : R).
Local Notation p4 := (@aer_excess_band_cap R Q T0 N3%:R N3 B4 0).
Local Notation P3 := (@aer_excess_initial_base R Q T0).
Hypotheses (bands : @aer_band_spacing R Q T0 c4 (eps/2) B4)
  (single : q = 1%N -> F0^+N3 <= pow (B4 0%N) eps)
  (ep : 0 < eps <= 1).

Local Notation sep := (@aer_separation_scale R q.-1).
Local Notation gap := (fun B4 => exp0 (d3*sep (2*B4))).
Local Notation tol0 := (fun p t => p*h2*Num.sqrt (I t)).
Local Notation w2 := (fun p1 t => (aer_excess_inverse_coefficient p1 (level t))^-1).
Local Notation split1 := (fun (L : seq Z0) p1 B4 t =>
  forall x0 y0, x0 \in L -> y0 \in L -> x0 != y0 ->
    gap B4* p1*Num.sqrt (I t) <= mdist (x0 : Zs) y0).
Local Notation ready := (fun B4 eps t H4 =>
  B4+1 < level t < 2*B4-1 ->
  3*(I t/pow B4 eps) <= D3 t -> 10*H4 <= D3 t ->
  tilt0 (2*exp0 t) <= G0 (2*exp0 t) /\
  witness t ((pow B4 eps)^+2*exp0 (-level t)) (exp0 (-level t)/pow B4 eps)).
Local Notation active := (fun t B4 eps (L : seq Z0) p1 =>
  exists dU H4, [ /\ 0 <= H4 <= D3 t, diff (mom L) t dU,
    dU <= 2*D3 t+(10*H4+debt t),
    4*w2 p1 t*D3 t <= R3 t+4*(w2 p1 t)^+2*mom L t+2*w2 p1 t*(10*H4+debt t) &
    ((multi L = false -> H4 = 0) /\
    (multi L -> 0 <= gain (level t) /\ 40 <= level t/64*gain (level t) /\
      dZ t+gain (level t)*H4 <= debt t)) /\ ready B4 eps t H4 ]).

Local Notation goal := (fun i =>
  @aer_excess_output R n m S U K phi psi k tube V g y l tilt mu x v
    (log0 roof) T0 F0 (B4 i) eps L1 C0 (1/4) Q0 L0).
Local Notation ok := (fun B0' => ready B0' eps).

(** Source for [aer_excess_setting_result]: blueprint ex:bands.
    The band carrying the final comparison supplies
    the whole traversal and the flux bound at any
    witness chosen on its interior. *)
Theorem aer_excess_setting_result :
    exists i, (i <= Q)%N /\ goal i.
Proof.
have [vp _ sv ix end1] := aer_excess_clock_intervals clock.
have [_ constants _ cutoff] := aer_excess_setting_chart prepared.
have [law0 prices _ speed _] := aer_excess_setting_prices prepared.
have [_ _ _ inner0 _] := aer_excess_setting_cut prepared.
have [large _ _ _ _] := aer_excess_thresholds_start prices.
have [mn ln hi] := aer_excess_thresholds_bands prices.
have [area0 _ _ _ _] := aer_excess_thresholds_volume prices.
have [_ _ hp _ _] := aer_excess_constants_lists law0.
have [dn step _] := aer_excess_constants_split law0.
have [cn _ _] := aer_excess_constants_merge law0.
have wide0 := (aer_excess_constants_size law0).2.
have [lo top0] := andP (aer_excess_run_levels run ix).
have top1 : a0 <= T0.
  have half : T0/2 <= T0 by apply: ler_piMr; [exact (ltW tp)|rewrite invf_le1 ?ltr0n ?ler1n].
  exact (le_trans lo (le_trans top0 half)).
have [ln0 high1 _ _ _] := @aer_excess_first_scales R Q T0 tp logT large ln hi top1.
have size0 : 2 <= F0 := le_trans (ltac:(by rewrite ler_nat) : (2:R) <= 4) fp.
have first : F0 <= a0 by rewrite expr2; exact (ler_peMr (le_trans ler01 f1) f1).
have a64 := le_trans (ltac:(by rewrite ler_nat) : (64:R) <= 256) (le_trans large first).
have lower0 : log0 L0 <= a0.
  have le : B3 <= Lm+B3 by rewrite lerDr !mulr_ge0 ?ler0n ?exprn_ge0.
  have bound := le_trans (aer_excess_window_constant l1).2 (le_trans le (le_trans area0 first)).
  have upper := real_exponential_tangent laws (log0 L0).
  rewrite (real_exponential_logarithm laws (lt_le_trans ltr01 l1)) in upper.
  apply: (le_trans _ (le_trans upper bound)); by rewrite lerDr ler01.
have [u [small0 high0]] := aer_excess_setting_lists prepared.
pose lists := (fun t => items (u t)).
have [L [ok0 start]] := @aer_excess_setting_start R n m curved j Q k kappa S U W A K phi psi
  tube Xi D V P rho p0 h y l T0 Z DZ qp A0 B0 t0 C1 tc delta d1 Cp Cb Cs ts
  C M E0 F1 C2 x f eta df D0 Q0 s v L0 e I z dA Z2 dZ J2 M3 h2
  tg b beta p3 g0 C3 C4 d3 k0 prepared
  B4 eps bands single ep u high0.
have moment0 := @aer_excess_setting_moment R n m curved j q k kappa S U W A K phi psi
  tube Xi D V P rho p0 h y l T0 Z DZ qp A0 B0 t0 C1 tc delta d1 Cp Cb Cs ts
  C M E0 F1 C2 x f eta df F0 D0 Q0 s v L0 e I z dA Z2 dZ J2 M3 h2
  tg b beta p3 g0 C3 C4 d3 k0 prepared.
have merge0 := @aer_excess_setting_merge R n m curved j q k kappa S U W A K phi psi
  tube Xi D V P rho p0 h y l T0 Z DZ qp A0 B0 t0 C1 tc delta d1 Cp Cb Cs ts
  C M E0 F1 C2 x f eta df F0 D0 Q0 s v L0 e I z dA Z2 dZ J2 M3 h2
  tg b beta p3 g0 C3 C4 d3 k0 prepared.
have space0 := @aer_excess_band_space R Q T0 tp logT large ln hi k0 B4 eps bands ep.
have order0 i (iq : (i <= Q)%N) : pow (B4 i) eps <= T0 :=
  (@aer_excess_band_room R Q T0 large k0 B4 eps bands ep i iq).2.2.
have motion0 := @aer_excess_setting_motion R n m curved j q k kappa S U W A K phi psi
  tube Xi D V P rho p0 h y l T0 Z DZ qp A0 B0 t0 C1 tc delta d1 Cp Cb Cs ts
  C M E0 F1 C2 x f eta df F0 D0 Q0 s v L0 e I z dA Z2 dZ J2 M3 h2
  tg b beta p3 g0 C3 C4 d3 k0 prepared u small0.
have cover0 := @aer_excess_setting_cover R n m curved j q k kappa S U W A K phi psi
  tube Xi D V P rho p0 h y l T0 Z DZ qp A0 B0 t0 C1 tc delta d1 Cp Cb Cs ts
  C M E0 F1 C2 x f eta df F0 D0 Q0 s v L0 e I z dA Z2 dZ J2 M3 h2
  tg b beta p3 g0 C3 C4 d3 k0 prepared u small0.
have advance t (it : path t) i (iq : (i <= Q)%N) (big0 : 1 < B4 i)
    (_ : B4 i <= T0) (bound : level t <= 2*B4 i) L2 p1 :
    uniq L2 -> well L2 -> min0 <= p1 -> p1 <= pow (B4 i) eps ->
    split1 L2 p1 (B4 i) t -> mom L2 t <= 2* p1*I t ->
    (forall y0, y0 \in L2 -> exists x0, lists t x0 /\ mdist (y0 : Zs) x0 <= tol0 p1 t) ->
    active t (B4 i) eps L2 p1.
  have [win _] := aer_excess_current clock it.
  have [b1 lg nn cap0] := @aer_excess_separation_scales R Q T0 tp logT large ln hi
    (level t) (2*B4 i) (aer_excess_window_level win) bound.
  exact (@aer_excess_setting_current R n m curved j q k kappa S U W A K phi psi
  tube Xi D V P rho p0 h y l T0 Z DZ qp A0 B0 t0 C1 tc delta d1 Cp Cb Cs ts
  C M E0 F1 C2 x f eta df F0 D0 Q0 s v L0 e I z dA Z2 dZ J2 M3 h2
  tg b beta p3 g0 C3 C4 d3 k0 prepared u
    small0 high0 t (B4 i) eps L2 p1 it big0 (andP ep).2 (order0 _ iq) b1 lg nn cap0).

have initial : exists V0 p0', [ /\ well V0,
    @aer_excess_state R Zs 20 Q lower a0 min0 h2 level I Z2 dZ mom lists V0 p0' lower &
    p0' <= p4 ] by exists L,p4; split.
destruct (@aer_excess_bands R Q T0 N3%:R N3 B4 eps C4 d3
  (log0 s) lower (log0 roof) e L0 L1 C0 (1/4) Q0 h2 I body (grow G0) Z2 dA dZ
  D3 Y3 R3 J2 (andP ep).1 (ler0n R N3) cn dn wide0 size0 ln0 high1 bands single
  run bank sv a64 lower0 (le_trans ler01 speed) (le_trans mn first) hp
  (aer_excess_estimates_rate account) (aer_excess_estimates_error account)
  (aer_excess_estimates_reserve account) (aer_excess_estimates_speed account)
  (aer_excess_estimates_scalar account) Zs mom lists ok
  (fun t _ u0 uq _ => (moment0 u0 t uq).1)
  (fun t it u0 uq sz s1 p1 _ _ v0 vq _ => merge0 t u0 p1 s1 v0 it uq sz vq)
  (fun t _ u0 uq _ => (moment0 u0 t uq).2)
  (fun t it p1 => motion0 t p1 it) (fun i iq _ _ => space0 i d3 h2 top1 dn step iq)
  (fun t it u0 p1 => cover0 t u0 p1 it) (fun i iq _ _ => order0 i iq)
  advance initial)
  as [i [iq [le [multi0 [start0 [end2 [H4 [last0 curve0 single0 ready0]]]]]]]].
exists i; split=> //.
exists multi0,start0,end2,e,body,I,Z2,dA,dZ,D3,Y3,H4,f.
exact (conj last0 (conj le (conj run (conj curve0 (conj single0
  (conj (aer_chart_cutoff_continuous cutoff) (conj (aer_cutoff_values cutoff)
    (conj inner0 (conj (fun z0 nz => (aer_cutoff_outside cutoff nz).1) ready0))))))))).
Qed.
End ExcessSettingResult.
