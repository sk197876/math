(** OpenAI (2026), Section 5. The preceding radial comparison. *)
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
  ExcessWellsStart ExcessInitialComparison.
From Federer Require Import CircularTrigonometryUP CircularTrigonometrySealed.
From Federer Require Import RealDerivativeContinuity.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessSettingInitial.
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

Variable P3 : R.
Local Notation sep := (@aer_separation_scale R q.-1).
Local Notation b0 := (sep (adjust a0)).
Local Notation R0 := (if (1 < q)%N then exp0 (6*b0) else 0).
Local Notation root0 := (Num.sqrt (local0 a0 lower)).
Local Notation r1 := (10*(32*(a0^+9*R0)*root0)).
Local Notation earlier := (fun t => recent t /\ lower-(8*L0)^-1 <= t).
Local Notation M4 := (P3^+k0).
Local Notation I3 := (I lower).
Local Notation d2 := ((8*C0)^-1).
Local Notation w2 := (d2/(8*M4)).
Local Notation wells0 := (fun (u : listQ) (L : seq Z0) => forall i,
  exists v0, v0 \in L /\ mdist (scale u i) v0 <= q%:R*r1+diff0 a0 lower).
Local Notation label := (fun (u : listQ) => exists f0 : 'I_q -> bool,
  (forall c, exists i, f0 i = c) /\
  forall i j, f0 i != f0 j -> r1 <= mdist (scale u i) (scale u j)).

Variable u : listQ.
Hypotheses (list0 : cfg (back x) (band a0 lower) (da a0) u)
  (money : paid a0 lower) (fit : F0 <= P3) (factor : 0 <= R0 <= P3^+6)
  (short : (1 < q)%N -> exp0 b0 <= T0) (bound0 : M4 <= T0).
Local Notation hist := (aer_excess_setting_history prepared).
Local Notation ip := (aer_excess_history_value hist).
Local Notation trap := (aer_excess_history_trap hist).

(** Source for [aer_excess_setting_split]: blueprint
    eq:ex:threshold-cells and ex:initialization. *)
Theorem aer_excess_setting_split :
    label u -> Z2 lower <= (a0^+20)^-1*I3.
Proof.
move=> split0'.
have [geom _ _ _] := aer_excess_setting_chart prepared.
have groups := @aer_excess_initial_split R d0 q a0 u l (exp0 lower) b0
  (aer_excess_domain_radius geom) (real_exponential_positive laws lower)
  (lt_le_trans ltr01 a1) split0'.
apply: (aer_excess_history_split hist).
exact (@aer_excess_setting_past R n m curved j q k kappa S U W A K phi psi
  tube Xi D V P rho p0 h y l T0 Z DZ qp A0 B0 t0 C1 tc delta d1 Cp Cb Cs ts
  C M E0 F1 C2 x f eta df F0 D0 Q0 s v L0 e I z dA Z2 dZ J2 M3 h2
  tg b beta p3 g0 C3 C4 d3 k0 prepared u money list0 groups).
Qed.

(** Source for [aer_excess_setting_initial]: blueprint ex:initialization.
    The same estimate applies at the initial radius
    and on the preceding interval used for a singleton. *)
Theorem aer_excess_setting_initial t L :
    earlier t -> uniq L -> wells0 u L -> mom L t <= M4*I3.
Proof.
move=> [it time] uq entries.
have [mn jp kn kp flat] := aer_excess_setting_dimension prepared.
have [geom constants chart cutoff] := aer_excess_setting_chart prepared.
have [law0 prices order l1' dn] := aer_excess_setting_prices prepared.
have [off on away inner0 eta0] := aer_excess_setting_cut prepared.
have [mt rt near1] := aer_excess_setting_measure prepared.
have [large first start begin large0] := aer_excess_thresholds_start prices.
have [win _] := aer_excess_past clock it.
have [vp _ _ _ _] := aer_excess_clock_intervals clock.
have half : exp0 lower/2 <= exp0 t.
  rewrite (real_exponential_logarithm laws vp).
  exact (@aer_excess_half_radius R v L0 t vp l1 time).
have sv : exp0 t <= exp0 lower by rewrite real_exponential_order (andP it).2.
have [cn _ _ _] := aer_excess_fixed_size constants.
have [range0 high0 _ _ _] := aer_excess_constants_exponents law0.
have [_ _ gap point vol] := aer_excess_thresholds_cover prices.
have [area0 tail peak _ _] := aer_excess_thresholds_volume prices.
have lp0 := (aer_excess_window_constant l1).2.
have ln0 : 0 <= Lm by rewrite mulr_ge0 ?exprn_ge0 ?ler0n.
have le : B3 <= Lm+B3 by rewrite lerDr.
have ll := le_trans lp0 (le_trans le (le_trans area0 fit)).
have low := (aer_excess_constants_size law0).1.
exact (@aer_excess_domain_initial R n m curved j q k kappa S U W A K phi psi
  tube Xi D V P rho p0 h y l T0 Z DZ qp A0 C1 delta Cp Cb C M E0 F1 C2
  x f eta df F0 D0 L0 (exp0 lower) t P3 I3 p3 R0 k0 u L
  geom chart cutoff kn flat jp mt rt off eta0 dn l1 tp logT large large0
  win (real_exponential_positive laws lower) (introT andP (conj half sv)) uq
  (ltW ip) trap.2 fit ll low range0 high0 (ltW cn) factor (le_trans gap fit)
  (le_trans point fit) (le_trans vol fit) (le_trans area0 fit)
  (le_trans tail fit) (le_trans peak fit) list0 entries).
Qed.

(** Source for [aer_excess_setting_single]: blueprint ex:initialization.
    The preceding radial inequality has no transition
    term for a singleton. *)
Theorem aer_excess_setting_single L t :
    uniq L -> size L = 1%N -> wells0 u L -> earlier t ->
    body t <= C0*(D3 t+Y3 t)+I3/8 /\
    exists V0 error, [ /\ V0 <= M4*I3, error <= d2*I3/2 &
      4*w2*D3 t <= R3 t+4*w2^+2*V0+2*w2*error ].
Proof.
move=> uq one entries [it time].
split; first exact (aer_excess_history_scalar hist it).
have [mn jp kn kp flat] := aer_excess_setting_dimension prepared.
have [geom constants chart cutoff] := aer_excess_setting_chart prepared.
have [law0 prices order l1' dn] := aer_excess_setting_prices prepared.
have [off on away inner0 eta0] := aer_excess_setting_cut prepared.
have [mt rt near1] := aer_excess_setting_measure prepared.
have [large first start begin large0] := aer_excess_thresholds_start prices.
have [vp _ _ ix vr] := aer_excess_clock_intervals clock.
have [win _] := aer_excess_past clock it.
have [cn _ _ _] := aer_excess_fixed_size constants.
have [a2 bn _ _ _ _] := aer_excess_fixed_rules constants.
have ap := lt_le_trans ltr01 a1.
have cp := (@aer_excess_scalar_positive R m q k A0 B0 (le_trans (ler0n R 2) a2) bn).2.
have ct := lt_le_trans ltr01 cp.
have [gp g1 gb _] := aer_excess_constants_decay law0.
have [_ _ bp half dim] := aer_excess_constants_exponents law0.
have [_ _ hp _ _] := aer_excess_constants_lists law0.
have [cheap _ _ _ step] := aer_excess_thresholds_height prices.
have cheap0 := le_trans (ltac:(by rewrite ler_nat) : (40:R) <= 46) cheap.
have lp := aer_excess_domain_radius geom.
have ep := real_exponential_positive laws lower.
have sp := real_exponential_positive laws t.
have sv : exp0 t <= exp0 lower by rewrite real_exponential_order (andP it).2.
have sub : exp0 lower/2 <= exp0 t.
  rewrite (real_exponential_logarithm laws vp).
  exact (@aer_excess_half_radius R v L0 t vp l1 time).
have rough := @aer_excess_initial_rough R d0 q T0 F0 a0 g0 beta C3 C1 (Cb beta) h2
  tp logT large (lexx _) (andP (aer_excess_window_level win)).2 gp g1 gb cheap0
  (ltW cn) (ltW hp) (aer_excess_constants_rough law0) step qp u l (exp0 lower) L b0
  lp ep short uq one entries.
have bound := @aer_excess_region_height R n m curved j q k kappa S U W A K
  phi psi Xi D V P rho p0 h y l T0 Z DZ qp A0 C1 delta Cp Cb x geom
  a0 (exp0 t) (exp0 lower) (da a0) beta u ap sp sv bp half dim list0.
have estimate : est L t a0 u (thresh a0 lower).
  move=> y0 hy pz near1'.
  have [small1 close] := rough (g y0) (exp0 t) sub (bound y0 hy pz near1').
  exact (conj small1 (or_introl close)).
have init := @aer_excess_setting_initial t L (conj it time) uq entries.
have price0 := @aer_excess_earlier_allowance R T0 F0 g0 a0 tp logT large (lexx _)
  gp cheap (exp0 lower) (exp0 t) I3 ep sp ip (mom L t) M4 sub trap.1 bound0 init.
have pt : past t := introT andP (conj (andP it).1 (le_trans (andP it).2 (ltW vr))).
have ok : well L by rewrite one qp.
destruct (@aer_excess_setting_vertical R n m curved j q k kappa S U W A K phi psi
  tube Xi D V P rho p0 h y l T0 Z DZ qp A0 B0 t0 C1 tc delta d1 Cp Cb Cs ts
  C M E0 F1 C2 x f eta df F0 D0 Q0 s v L0 e I z dA Z2 dZ J2 M3 h2
  tg b beta p3 g0 C3 C4 d3 k0 prepared t a0 u
  (thresh a0 lower) L pt win uq ok estimate price0)
  as [dU [flux [_ _ _ _ [pay _]]]].
have d2n : 0 <= d2 by rewrite invr_ge0; exact (mulr_ge0 (ler0n R 8) (ltW ct)).
have m4n := exprn_ge0 k0 (le_trans (le_trans ler01 f1) fit).
have nn : 0 <= w2 := divr_ge0 d2n (mulr_ge0 (ler0n R 8) m4n).
have paid0 := pay w2 nn.
rewrite one /= !mulr0 add0r in paid0.
exists (mom L t),(amount a0 t); split=> //.
exact (aer_excess_history_error hist it).
Qed.
End ExcessSettingInitial.
