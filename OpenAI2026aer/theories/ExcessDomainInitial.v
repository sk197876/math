(** OpenAI (2026), Section 5. The initial moment on a moving chart. *)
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
  ExcessRegularTime ExcessScalarUse ExcessBank ExcessAdjusted ExcessUnitTests ExcessTranslation
  ExcessUnitMass ExcessUnitBounds ExcessChartTail ExcessChartAverages
  ExcessMomentRate ContactDomination ContactProbability ContactChart NearHitGaussian
  FluxTiltUnit FluxPatchRoom ExcessVertical ExcessChartMoment ExcessWells ExcessWellsField
  ExcessLogIntegral ExcessIntegratedMove RealIntegrals HeightAction HeightGauge
  ChartPullback NormalCoordinateFrame IntegralCauchy ConfigurationEstimates NormalList ExcessRegion ChargeKernel
  ExcessScalePrice ExcessRegionKernel ExcessDomainMoment ExcessInitialData
  ExcessWindow ExcessDomainTail.
From Federer Require Import CircularTrigonometryUP CircularTrigonometrySealed.
From Federer Require Import MonotoneDaniellIntegralUP FunctionLatticeUP
  NormMetricScaleContinuity RealDerivativeContinuity MeasureAlmostBasic SummableRealArithmetic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessDomainInitial.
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
Local Notation G0 := (fun u => avg mu (x,u)).
Local Notation Lm := (q%:R*2^+m : R).
Local Notation N0 := (fun w => price*val0 (push (coord nu)) w).
Local Notation area := (fun s => N0 (gg s)).
Local Notation energy := (fun w => val0 (push tilt) w+val0 (push ref) w).
Local Notation en := (fun z => aer_tube_tilt tube z+@aer_tube_weight R n m S U Xi D curved z).
Local Notation high := (fun a s => @aer_excess_outer_weight R m centre a s f).
Local Notation bulk := (fun s => aer_gaussian_weight centre s f).
Local Notation edge := (fun s => aer_gaussian_weight centre s eta).
Local Notation data0 := (@aer_excess_domain_measures R n m curved j q k kappa S U W A K
  phi psi tube Xi D V P rho p0 h y l T0 Z DZ).
Local Notation scaled := (fun x => (l^-1 *: g x : Zs)).
Local Notation funct := (@aer_height_action R [the topologicalType of X1]
  [the topologicalType of Zs] V).
Local Notation moment := (fun R0 L => @aer_excess_moment R d0 R0 L).
Local Notation curve := (fun L u => price*
  funct (pull (gg u)) (fun z => scaled (pos z)) (moment u L)).
Local Notation mom := (fun L t => curve L (exp0 t)).
Local Notation test := (fun w z => aer_chart_lift phi1 psi1 K1 w (p z)).
Local Notation kernel := (fun s z => price*test (gg s) z).
Local Notation rest := (fun a s z => s^+2*(price*test (high a s) z)).
Local Notation intw := (fun f a => is_measure_integral weight (real_total_integrand f) a%:E).
Local Notation I0 := (fun x => Z (phi x)).
Local Notation frame := (@aer_normal_frame_constant R).
Local Notation proj0 := (psi1 @` K1).
Local Notation patch0 := (fun r => psi @` ob (back x) (l*r)).
Local Notation region0 := (fun r => p @^-1` patch0 r).
Local Notation dist0 := (fun z => mdist centre (phi1 (p z))).
Local Notation dist := (fun u z => aer_list_distance qp u (g z)).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation Jm := (pow (2*pi) (-(m%:R/2))).
Local Notation Hm := (Jm*exp0 (-(9/2))).
Local Notation energy0 := (fun L s z => kernel s z*moment s L (scaled z)).

Variables (L0 v t P3 I3 p3 R0 : R) (k0 : nat) (u : listQ) (L : seq Z0).
Local Notation B3 := (L0*pow 2 (10-2)).
Local Notation A3 := ((D0+1)*(Lm+B3+1)).
Local Notation s := (exp0 t).
Local Notation a0 := (F0^+2).
Local Notation da := (exp0 (-@aer_excess_adjusted R a0)).
Local Notation J3 := (v^+2*exp0 (-a0)).
Local Notation root := (Num.sqrt J3).
Local Notation tol := (q%:R*(10*(32*(a0^+9*R0)*root))+8*C1*a0^+9*root).
Local Notation large0 := (cfg (back x) (l*(2*a0*v)) da u).
Local Notation covered :=
  (forall i, exists v0, v0 \in L /\ mdist (scale u i) v0 <= tol).
Local Notation window := (@aer_excess_window R T0 F0 L0 G0 a0 t).
Variables (geom : domain) (chart : sys) (cutoff : cut).
Local Notation ck := (aer_gaussian_compact chart).
Local Notation cf := (aer_chart_cutoff_continuous cutoff).
Local Notation values := (aer_cutoff_values cutoff).
Local Notation setting := (aer_excess_domain_tube geom).
Local Notation mm := (setting.2.2.2.2.2.1.1.1).
Hypotheses (kn : 0 <= k) (flat : curved = false -> k = 0).
Hypotheses (jp : (2 <= j)%N) (mt : is_measure tau) (rt : is_radon_measure tau)
  (off : forall z0, ~ patch z0 -> f z0 = 0 /\ eta z0 = 0)
  (cap : forall z0, eta z0 <= D0) (dn : 0 <= D0)
  (l1 : 1 <= L0) (tp : 0 < T0) (logT : log0 T0 <= F0/2)
  (large : 256 <= F0) (wide : log0 (5*2^+m) <= F0).

(** Source for [aer_excess_domain_initial]: blueprint ex:initialization.
    The enlarged list on the threshold ball serves at
    every radius between half the threshold and the
    threshold. The preceding radial argument therefore
    uses one fixed set of wells. *)
Theorem aer_excess_domain_initial :
    window -> 0 < v -> v/2 <= s <= v -> uniq L ->
    0 <= I3 -> J3 <= L0*I3 -> F0 <= P3 -> L0 <= P3 ->
    ((3* m+30)*7+2 <= k0)%N -> 2 < p3 <= 3 -> m%:R*(1/2-1/p3) < 1 ->
    0 <= C1 -> 0 <= R0 <= P3^+6 -> 320*q%:R+8*C1 <= P3 ->
    2*Cp p3 <= P3 -> 1+q%:R*top <= P3 ->
    Lm+B3 <= P3 -> A3 <= P3 -> Jm*2^+m <= P3 ->
    large0 -> covered -> mom L t <= P3^+k0*I3.
Proof.
move=> good vp /andP[half sv] uq inn ji fit ll deg range0 sub0 cn bound
  fee cost vol area0 high0 peak list0 entries.
have lp := aer_excess_domain_radius geom.
have sp := real_exponential_positive laws t.
have fm := le_trans (ler1n R 256) large.
have huge := le_trans (ltac:(by rewrite ler_nat) : (8:R) <= 256) (le_trans large fit).
have [first _ adj _ _] := @aer_excess_adjusted_room R T0 F0 a0 tp logT large
  (lexx _) (andP (aer_excess_window_level good)).2.
have one : da <= 1.
  by rewrite -[leRHS](real_exponential_zero laws) real_exponential_order
    oppr_le0 (le_trans ler01 (le_trans fm adj)).
have [base [a1 _ _ outer _]] :=
  @aer_excess_domain_tail R n m curved j q k kappa S U W A K
  phi psi tube Xi D V P rho p0 h y l T0 Z DZ qp C M E0 F1 C2 x f eta df
  F0 D0 L0 a0 t geom chart cutoff jp mt rt off cap dn l1 tp logT large wide good.
have cheap : (a0^+23)^-1 <= 1.
  by rewrite invf_le1 ?exprn_ege1 ?(le_trans fm first) //
    exprn_gt0 //; exact (lt_le_trans ltr01 (le_trans fm first)).
have en := ltW (real_exponential_positive laws (-a0)).
have tail : s^+2*N0 (high a0 s) <= P3*J3.
  have an := le_trans ler01 a1.
  have pay := ler_piMl (mulr_ge0 an (mulr_ge0 (sqr_ge0 s) en)) cheap.
  exact (le_trans outer (le_trans pay (ler_pM an (mulr_ge0 (sqr_ge0 s) en)
    high0 (ler_wpM2r en (lerXn2r 2 (ltW sp) (ltW vp) sv))))).
have [mw _ ig ih] := @aer_excess_domain_tests R n m curved j q k kappa S U W A K
  phi psi tube Xi D V P rho p0 h y l T0 Z DZ C M E0 F1 C2 x f eta df
  geom chart cutoff a0 s sp.
have [_ _ _ iu] := @aer_excess_domain_moment R n m curved j q k kappa S U W A K
  phi psi tube Xi D V P rho p0 h y l T0 Z DZ C M E0 F1 C2 x f eta df
  geom chart cutoff kn flat L t uq.
have gn := @aer_excess_region_peak R n m curved j q k kappa S U W A K
  phi psi Xi D V P rho p0 h y l T0 Z DZ x f eta df geom cutoff
  s v P3 sp vp half peak.
have [hn out] := @aer_excess_region_rest R n m curved j q k kappa S U W A K
  phi psi Xi D V P rho p0 h y l T0 Z DZ x f eta df geom cutoff
  a0 s v L (sqr_ge0 F0) sp sv uq.
have [b0 [w0 [_ /andP[_ upper] ma ww pay]]] := aer_excess_configuration_mass list0.
have [w1 [it wn moment0]] := @aer_excess_configuration_moments R n m A0 S U V P psi d0 q qp
  C1 delta Cp Cb Z1 (back x) (l*(2*a0*v)) da u list0 p3 (andP range0).1 sub0.
exact (@aer_excess_initial_data R X weight mw d0 m q qp (region0 (2*a0*v))
  (kernel s) (rest a0 s) u g l s L k0 P3 F0 I3 L0 v p3 (Cp p3) C1 top R0
  (area s) (s^+2*N0 (high a0 s)) (mom L t) w0 w1 b0 lp sp vp uq fm fit huge
  inn ji ll deg range0 cn bound fee cost one vol upper pay ma ww wn moment0 it entries
  ig ih iu (le_trans base area0) tail gn hn out).
Qed.
End ExcessDomainInitial.
