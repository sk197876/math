(** OpenAI (2026), Section 5. Moving moments on the inherited chart. *)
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
  ChartPullback NormalCoordinateFrame IntegralCauchy.
From Federer Require Import MonotoneDaniellIntegralUP FunctionLatticeUP
  NormMetricScaleContinuity RealDerivativeContinuity MeasureAlmostBasic SummableRealArithmetic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessDomainMoment.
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
Variables (geom : domain) (chart : sys) (cutoff : cut).
Local Notation ck := (aer_gaussian_compact chart).
Local Notation cf := (aer_chart_cutoff_continuous cutoff).
Local Notation values := (aer_cutoff_values cutoff).
Local Notation setting := (aer_excess_domain_tube geom).
Local Notation mm := (setting.2.2.2.2.2.1.1.1).
Hypotheses (kn : 0 <= k) (flat : curved = false -> k = 0).

Local Lemma excess_domain_weight :
    weight = measure_pushforward pos V.
Proof.
by rewrite /local_varifold_weight /varifold_weight /allard_local_to_ambient
  /measure_pushforward /preimage.
Qed.

(** Source for [aer_excess_domain_tests]: blueprint
    eq:ex:moment-derivative and eq:ex:rough-height.
    The two mass integrals use the ambient weight.
    The outer one includes the square of the radius. *)
Theorem aer_excess_domain_tests a s : 0 < s ->
    [ /\ is_measure weight, forall z, 0 <= kernel s z, intw (kernel s) (area s) &
      intw (rest a s) (s^+2*N0 (high a s)) ].
Proof.
move=> sp.
have lp := aer_excess_domain_radius geom.
have pp : 0 < price by rewrite invr_gt0 exprn_gt0.
have it := @aer_excess_domain_mass R n m curved j q k kappa S U W A K phi psi
  tube Xi D V P rho p0 h y l T0 Z DZ C M E0 F1 C2 x f eta df geom chart cutoff s sp.
have [_ [_ [_ [ih _]]]] := @aer_excess_domain_averages R n m curved j q k kappa
  S U W A K phi psi tube Xi D V P rho p0 h y l T0 Z DZ C M E0 F1 C2
  x f eta df geom chart cutoff a s sp.
split.
- by rewrite excess_domain_weight; exact (measure_pushforward_is_measure pos mm).
- move=> z; apply: (mulr_ge0 (ltW pp)).
  case: (pselect ((psi1 @` K1) (p z)))=> pz.
  + rewrite (aer_chart_lift_on _ _ pz).
    exact (mulr_ge0 (andP (values _)).1 (ltW (aer_gaussian_positive centre m sp _))).
  by rewrite (aer_chart_lift_off _ _ pz).
- rewrite excess_domain_weight; exact (@aer_real_pushforward R X1 V mm X pos
    (kernel s) _ (real_total_integral_scale mm price it)).
rewrite excess_domain_weight; exact (@aer_real_pushforward R X1 V mm X pos
  (rest a s) _ (real_total_integral_scale mm (s^+2) (real_total_integral_scale mm price ih))).
Qed.

(** Source for [aer_excess_domain_moment]: blueprint
    eq:ex:moment-derivative. Each collection of distinct
    wells gives a continuous curve on all log scales. *)
Theorem aer_excess_domain_moment (L : seq Z0) t : uniq L ->
    [ /\ 0 <= mom L t, {for t, continuous (mom L : line -> line)},
      int (fun z => price*(pull (gg (exp0 t)) z*moment (exp0 t) L (scaled (pos z))))
        (mom L t) &
      intw (fun z => kernel (exp0 t) z*moment (exp0 t) L (scaled z)) (mom L t) ].
Proof.
move=> uq.
have sp := real_exponential_positive laws t.
destruct (@aer_excess_vertical R n m curved j q k kappa S U W A K phi psi tube
  Xi D V P rho p0 h y l T0 Z DZ C M E0 F1 d kn flat geom chart)
  as [sw [_ [w [D1 [D2 [_ di dz fr gauge]]]]]].
destruct (@aer_excess_moving_derivative R m n S W A1 K1 phi1 psi1 C M E0 F1 l d chart
  k U tube Xi D curved V P setting d0 W Z1 D2 (frame w) sw dz gauge centre 1 f eta df cutoff
  L price (exp0 t) uq sp) as [iu [dU [iv du]]].
have [_ gn _ _] := aer_excess_domain_tests 0 sp.
have same : int (fun z => kernel (exp0 t) (pos z)*moment (exp0 t) L (scaled (pos z)))
    (mom L t).
  move: iu; congr (is_measure_integral _ (real_total_integrand _) _).
  by apply: funext=> z; rewrite mulrA.
split.
- apply: (aer_real_integral_nonnegative mm same).
  apply: (measure_almost_everywhere_mono mm _ (measure_almost_everywhere_true mm))=> z _.
  exact (mulr_ge0 (gn _) (@aer_excess_moment_nonnegative R d0 _ _ _)).
- exact (real_derivative_continuous_at (@aer_excess_log_derivative R (curve L) t dU du)).
- exact iu.
rewrite excess_domain_weight; exact (@aer_real_pushforward R X1 V mm X pos
  (fun z => kernel (exp0 t) z*moment (exp0 t) L (scaled z)) _ same).
Qed.

(** Source for [aer_excess_domain_merge]: blueprint eq:ex:merge-rule.
    The area estimate enters only through the integral
    of the cutoff Gaussian. *)
Theorem aer_excess_domain_merge (L M0 : seq Z0) t I C3 J3 b :
    uniq L -> uniq M0 -> 0 <= I ->
    2*(size L).+1%:R <= C3 -> 2*area (exp0 t) <= C3 ->
    (forall x, x \in L -> exists y, y \in M0 /\ mdist (x : Zs) y <= J3*b*Num.sqrt I) ->
    mom M0 t <= C3*(mom L t+J3^+2*b^+2*I).
Proof.
move=> uq uq0 ip big small route.
have lp := aer_excess_domain_radius geom.
have pp : 0 < price by rewrite invr_gt0 exprn_gt0.
have sp := real_exponential_positive laws t.
have [un _ iu _] := aer_excess_domain_moment t uq.
have [_ _ iv _] := aer_excess_domain_moment t uq0.
have [_ gn _ _] := aer_excess_domain_tests 0 sp.
have it := @aer_excess_domain_mass R n m curved j q k kappa S U W A K phi psi
  tube Xi D V P rho p0 h y l T0 Z DZ C M E0 F1 C2 x f eta df geom chart cutoff _ sp.
have pos0 z : 0 <= pull (gg (exp0 t)) z.
  by rewrite -(ler_pM2l pp) mulr0; exact (gn (pos z)).
exact (@aer_excess_integrated_move R d0 X1 V (exp0 t) price (pull (gg (exp0 t)))
  (fun z => scaled (pos z)) I C3 J3 b L M0 _ _ _ mm sp (ltW pp) pos0 ip big small un
  uq uq0 route it iu iv).
Qed.
End ExcessDomainMoment.
