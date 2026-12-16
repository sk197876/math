(** OpenAI (2026), Section 5. The vertical estimate after absorption. *)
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
  ExcessCharges ExcessVertical ExcessChartMoment ExcessWells ExcessWellsField
  ExcessLogIntegral ExcessIntegratedMove RealIntegrals HeightAction HeightGauge
  ChartPullback NormalCoordinateFrame IntegralCauchy ExcessDomainMoment ExcessChartWells
  ExcessChartWitness ExcessIntegralError ExcessWellBody ShapeTrace NormalErrorFactor
  ExcessVerticalPrice ExcessGeometricTotal ExcessFar NormalList ExcessDomainWells ExcessWindow ExcessDomainTail.
From Federer Require Import MonotoneDaniellIntegralUP FunctionLatticeUP
  NormMetricScaleContinuity RealDerivativeContinuity MeasureAlmostBasic SummableRealArithmetic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessVerticalUse.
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
Variables (a t : R) (u : listQ) (r z b g0 : R) (L : seq Z0).
Local Notation s := (exp0 t).
Local Notation diff0 := ((a^+20)^-1).
Local Notation E3 := (exp0 (-(g0*a))).
Local Notation coeff := (10*q%:R*(4*diff0^+2)).
Local Notation normal := (b*gamma).
Local Notation budget := (@aer_excess_vertical_budget R m n k C2 b).
Local Notation far := (@aer_contact_far_measure R n m k S U tube V K phi psi
  d0 Z1 q qp u r).
Local Notation tr0 := (val0 (push far) (gg s)).
Local Notation multi := (1 < size L)%N.
Local Notation tr1 := (if multi then tr0 else 0).
Local Notation times := (fun x => s^+2*(price*x)).
Local Notation transition := (times tr1).
Local Notation D3 := (s^+2*tilt0 s).
Local Notation R3 := (times z).
Local Notation proj0 := (psi1 @` K1).
Local Notation close0 := (fun z0 => @aer_excess_near_well R d0 s L diff0 (scaled z0)).
Local Notation radius := (fun z0 => mdist centre (phi1 (p z0)) <= a*s).
Local Notation far0 := (fun z0 => r < aer_list_distance qp u (g z0)).
Local Notation estimate := (forall z0, supp z0 -> proj0 (p z0) -> radius z0 ->
  moment s L (scaled z0) <= E3*s^+2 /\ (close0 z0 \/ (multi /\ far0 z0))).
Local Notation error := (@aer_excess_height_error R m n normal E3 coeff (mom L t)
  (times (energy (bulk s))) D3 (s^+2*N0 (high a s)) (times (energy (edge s)))
  (s^+2*N0 (edge s))).
Local Notation witness := (@aer_excess_flux_witness R m n S U K1 phi1 psi1 k tube V
  d0 l centre s price f g).
Variables (L0 : R).
Local Notation B3 := (L0*pow 2 (10-2)).
Local Notation A3 := ((D0+1)*(Lm+B3+1)).
Local Notation I := (s^+2*exp0 (-a)).
Local Notation window := (@aer_excess_window R T0 F0 L0 G0 a t).
Local Notation K3 := (@aer_excess_geometric_constant R n).
Local Notation H3 := (17+12*n%:R+m%:R : R).
Local Notation allow := (exp0 (g0*a/2)).
Local Notation fee := (diff0*I).
Variables (geom : domain) (chart : sys) (cutoff : cut).
Local Notation ck := (aer_gaussian_compact chart).
Local Notation cf := (aer_chart_cutoff_continuous cutoff).
Local Notation values := (aer_cutoff_values cutoff).
Local Notation setting := (aer_excess_domain_tube geom).
Local Notation mm := (setting.2.2.2.2.2.1.1.1).
Hypotheses (kn : 0 <= k) (flat : curved = false -> k = 0).
Hypotheses (mn : (m <= n)%N) (jp : (2 <= j)%N) (mt : is_measure tau) (rt : is_radon_measure tau)
  (off : forall z0, ~ patch z0 -> f z0 = 0 /\ eta z0 = 0)
  (cap : forall z0, eta z0 <= D0) (dn : 0 <= D0)
  (l1 : 1 <= L0) (tp : 0 < T0) (logT : log0 T0 <= F0/2)
  (large : 256 <= F0) (wide : log0 (5*2^+m) <= F0)
  (away : forall y0, 5 < mdist centre y0 -> f y0 = 0)
  (gp : 0 < g0) (gk : 2*g0 <= kappa) (big : 46 <= g0*F0) (budget0 : budget)
  (paid : K3*b <= g0*F0) (many : 40*q%:R <= F0) (cheap : H3*A3 <= F0).

Local Lemma excess_vertical_radial (w s0 tilt0' flux R0 U0 err : R) :
    0 <= w -> 2*tilt0' <= 2*s0^+2*flux+err ->
    4*w*s0^+2*flux <= R0+4*w^+2*U0 ->
    4*w*tilt0' <= R0+4*w^+2*U0+2*w*err.
Proof.
move=> wn field bound.
have paid0 := ler_wpM2l (mulr_ge0 (ler0n R 2) wn) field.
have eqn : 2*w*(2*tilt0') = 4*w*tilt0' by ring.
have id0 : 2*w*(2*s0^+2*flux+err) = 4*w*s0^+2*flux+2*w*err by ring.
rewrite eqn id0 in paid0.
exact (le_trans paid0 (lerD bound (lexx _))).
Qed.

(** Source for [aer_excess_vertical_use]: blueprint
    eq:ex:moment-derivative and eq:ex:radial-bound.
    No sign of the mixed flux is required here. The
    radial estimate holds for every nonnegative w. *)
Theorem aer_excess_vertical_use :
    window -> uniq L -> (size L <= q)%N -> radial s z -> estimate ->
    mom L t <= allow*I ->
    exists dU flux, [ /\ 0 <= transition <= D3, diff (mom L) t dU,
      dU <= 2*D3+(10*transition+fee),
      2*D3 <= 2*s^+2*flux+(10*transition+fee) &
      (forall w, 0 <= w -> 4*w*D3 <= R3+4*w^+2*mom L t+2*w*(10*transition+fee)) /\
      (forall Amax Fmin, mom L t <= s^+2*Amax -> Fmin <= flux -> witness Amax Fmin) ].
Proof.
move=> good uq count iz covered prior.
have sp := real_exponential_positive laws t.
have ip := mulr_ge0 (sqr_ge0 s) (ltW (real_exponential_positive laws (-a))).
have [lo hi] := andP (aer_excess_window_level good).
have [_ bounds] := @aer_excess_domain_tail R n m curved j q k kappa S U W A K
  phi psi tube Xi D V P rho p0 h y l T0 Z DZ qp C M E0 F1 C2 x f eta df
  F0 D0 L0 a t geom chart cutoff jp mt rt off cap dn l1 tp logT large wide good.
have small := addr_ge0 (ltW (lt_le_trans (aer_excess_domain_radius geom)
  (aer_excess_domain_parent geom))) (aer_excess_domain_height geom).
have tiny (yes : curved = true) : p0+h <= exp0 (-(kappa*T0)).
  by case: (aer_excess_domain_small geom)=> [[eqn _]|] //; rewrite yes in eqn.
have [bc _ half _ _] := @aer_excess_vertical_price R n T0 F0 a g0 kappa b p0 h curved q
  tp logT large lo hi gp gk budget0.1 paid many small tiny.
have high0 : error <= fee := @aer_excess_vertical_error R m n T0 F0 a g0 A3 kappa b p0 h
  curved q tp logT large lo hi gp gk big budget0.1 paid many small tiny I (mom L t)
  _ _ _ _ _ cheap ip prior bounds.
have a1 := le_trans (exprn_ege1 2 (le_trans (ler1n R 256) large)) lo.
have room := le_trans (ler_wpM2r (ltW sp) hi) (aer_excess_window_space good).
destruct (@aer_excess_domain_wells R n m curved j q k kappa S U W A K phi psi
  tube Xi D V P rho p0 h y l T0 Z DZ qp C M E0 F1 C2 x f eta df a t u r z b g0 L
  geom chart cutoff kn flat mn budget0 a1 room away bc half uq count iz covered)
  as [dU [flux [le du h1 h2 [h3 get]]]].
have pay := lerD (lexx (10*transition)) high0.
have step := le_trans h2 (lerD (lexx _) pay).
exists dU,flux; split=> //.
- exact (le_trans h1 (lerD (lexx _) pay)).
split; last exact get.
move=> w wn; exact (excess_vertical_radial wn step (h3 w)).
Qed.
End ExcessVerticalUse.
