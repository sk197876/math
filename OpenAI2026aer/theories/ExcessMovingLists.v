(** OpenAI (2026), Section 5. Inner lists and concentric enlargements. *)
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
  ExcessFuture ContactNodeMass NearHitGaussian ListMatching.
From Federer Require Import RealDerivativeContinuity.
From mathcomp Require Import realfun.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessMovingLists.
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
Hypotheses (jp : (2 <= j)%N) (kn : 0 <= k) (flat : curved = false -> k = 0)
  (geom : domain) (constants : fixed) (wide : 16*k <= kappa*T0)
  (near0 : mdist mid x <= 1) (mt : is_measure tau) (rt : is_radon_measure tau)
  (clock : clock0) (large : 256 <= F0) (mn : 0 <= M3) (dm : G1 <= M3)
  (cost0 : M3*4^+8 <= F0) (small : exp0 (-F0) <= d1).
Local Notation run := (aer_excess_clock_run clock).
Local Notation lp := (aer_excess_domain_radius geom).
Local Notation room := (aer_excess_domain_room geom).
Local Notation tp := (lt_le_trans ltr01 (aer_excess_clock_terminal clock)).
Local Notation logT := (aer_excess_clock_gap clock).
Local Notation budget0 := (aer_excess_clock_radius clock).
Local Notation cp := (lt_le_trans ltr01 (aer_excess_clock_size clock)).
Local Notation config := (@aer_excess_domain_lists R n m curved j q k kappa S U W A K
  phi psi tube Xi D V P rho p0 h y l T0 Z DZ qp A0 B0 t0 C1 tc delta d1 Cp Cb Cs ts
  jp kn geom constants wide flat).

(** Source for [aer_excess_moving_lists]: blueprint ex:initialization
    and eq:ex:rough-height. The function u chooses only
    the smaller lists. A compatible outer list is available
    at every intermediate level, including the endpoints. *)
Theorem aer_excess_moving_lists :
    exists u, inner u /\ high u.
Proof.
have cz := @compact_metric_subset_whole R YY cell (@aer_contact_cube_compact R m period).
have cj := @metric_subset_inclusion_continuous R YY cell.
have fm := @aer_contact_node_finite R m ZZ inc tau cz cj mt rt.
have [_ rp _ _ _] := aer_excess_clock_intervals clock.
have upper : exp0 (log0 roof) <= 1 by rewrite (real_exponential_logarithm laws rp); exact budget0.
have [c1 _ dp _] := aer_excess_fixed_size constants.
have [a2 _ _ _ _ _] := aer_excess_fixed_rules constants.
have tn := mulr_ge0 (le_trans (ler0n R 2) a2) (ltW (euclidean_unit_ball_volumeE R m).2).
have exists0 t : exists u : listQ, path t ->
    cfg (back x) (l*exp0 t) (rate t) u.
  case: (boolP (path t))=> it; last by exists (fun _ => 0).
  destruct (@aer_excess_configuration_at_time R n m k A0 S U tube Xi D curved V P
    K phi psi d0 q qp C1 delta Cp Cb Z1 rho y x l (log0 v) (log0 roof)
    T0 F0 L0 e body I run t M3 d1 lp room near0 fm cp upper it tp logT
    large mn dm cost0 small config) as [u hit0].
  by exists u.
have [u entry] := choice exists0.
exists u; split=> // t it a ia.
exact (@aer_excess_configuration_series R n m k A0 S U tube Xi D curved V P
  K phi psi d0 q qp C1 delta Cp Cb Z1 rho y x l (log0 v) (log0 roof)
  T0 F0 L0 e body I run t M3 d1 lp room near0 fm cp upper it tp logT
  large mn dm cost0 small config tn dp (aer_excess_fixed_overlap constants)
  (ltW c1) a (u t) ia (entry t it)).
Qed.

Variables (u : R -> listQ).
Local Notation c3 := (C1*Num.sqrt M3).
Local Notation radius := (fun t => (l*exp0 t : line)).
Local Notation root := (fun t => (Num.sqrt (I t) : line)).
Local Notation lists := (fun t => items (u t)).
Local Notation tol0 := (fun b t => b*h2*Num.sqrt (I t)).
Hypotheses (entry : inner u) (big : 3*c3 <= h2).

(** Source for [aer_excess_lists_motion]: blueprint ex:barrier.
    Continuity of the radius and of the square root
    of the envelope suffices for two-sided matching. *)
Theorem aer_excess_lists_motion t b :
    path t -> 1 <= b -> exists d, 0 < d /\
      forall r0, path r0 -> `|r0-t| < d ->
        (forall x0, lists t x0 -> exists y0, lists r0 y0 /\ mdist x0 y0 <= tol0 b t) /\
        (forall y0, lists r0 y0 -> exists x0, lists t x0 /\ mdist y0 x0 <= tol0 b t).
Proof.
move=> it b1.
have [c1 _ dp _] := aer_excess_fixed_size constants.
have [a2 _ _ _ _ _] := aer_excess_fixed_rules constants.
have tn := mulr_ge0 (le_trans (ler0n R 2) a2) (ltW (euclidean_unit_ball_volumeE R m).2).
have cn := mulr_ge0 (ltW c1) (sqrtr_ge0 M3).
have env := aer_excess_run_envelope run.
have pos y0 (iy : path y0) : 0 < root y0.
  by rewrite sqrtr_gt0; exact (aer_excess_envelope_positive env (aer_excess_run_value run) iy).
have cont y0 (iy : path y0) : {for y0, continuous root}.
  exact (@continuous_comp line line line I (@Num.sqrt R) y0
    (aer_excess_continuous env iy) (@sqrt_continuous R _)).
have cr y0 : {for y0, continuous radius}.
  exact (cvgM (cvg_cst _) (real_derivative_continuous_at (@aer_excess_exp_derivative R y0))).
have cost y0 (iy : path y0) : tol y0 <= l*(c3*root y0).
  have [_ eqn] := aer_excess_current clock iy.
  by rewrite [in leRHS]eqn (@aer_excess_list_tolerance R l (exp0 y0) C1 (level y0)
    (real_exponential_positive laws y0) M3 mn).
exact (@aer_excess_motion R n m U V p P d0 q g Ha (@hausdorff_measure_is_measure R X m)
  low top delta YY psi tn dp (aer_excess_fixed_overlap constants) (back x) l u radius root
  tol [set y0 | path y0] b c3 h2 lp cn big b1
  (fun y0 _ => mulr_gt0 lp (real_exponential_positive laws y0)) pos (fun y0 _ => cr y0)
  cont (fun y0 iy => aer_excess_configuration_list (@entry y0 iy)) cost t it).
Qed.
End ExcessMovingLists.
