(** OpenAI (2026), Section 5. The fibres of the inner list. *)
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
  ExcessScalePrice ExcessCoverage ExcessRegionKernel ExcessDomainMoment ExcessProjection
  FluxMatches.
From Federer Require Import CircularTrigonometryUP CircularTrigonometrySealed.
From Federer Require Import MonotoneDaniellIntegralUP FunctionLatticeUP
  NormMetricScaleContinuity RealDerivativeContinuity MeasureAlmostBasic SummableRealArithmetic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessDomainFibre.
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
Variables (t M3 b h2 I : R) (u : listQ) (L : seq Z0).
Local Notation s := (exp0 t).
Local Notation rate := (M3*exp0 (-(2*t-log0 I))).
Local Notation tol := (C1*(l*s)*Num.sqrt rate).
Local Notation H2 := (low*Hm).
Local Notation P2 := ((2:R)*64^+m).
Local Notation fibre := (fun i z => region0 s z /\ NZ (u i-g z) <= tol).
Local Notation price0 := (b*h2*Num.sqrt I).
Local Notation cover := (forall i, exists v, v \in L /\ mdist (scale u i) v <= price0).
Variables (geom : domain) (near0 : mdist mid x <= 1).
Local Notation lp := (aer_excess_domain_radius geom).
Local Notation sys0 := (aer_excess_domain_chart geom).
Local Notation ka := (aer_excess_domain_inside geom).
Hypotheses (jp : (2 <= j)%N) (kn : 0 <= k) (wide : 16*k <= kappa*T0)
  (s1 : s <= 1) (dd : delta <= 1/2) (list0 : cfg (back x) (l*s) rate u).

(** Source for [aer_excess_domain_fibre]: blueprint ex:barrier
    and eq:ex:rough-height. The exceptional set in the
    majority estimate costs at most half the area.
    The lower bound holds for every entry separately. *)
Theorem aer_excess_domain_fibre :
    exists v : R, low*(l*s)^+m <= v /\
      forall i, ((v/2/P2)%:E <= weight [set z | fibre i z])%E.
Proof.
have [v [w [vol /andP[lo _] _ _ _]]] := aer_excess_configuration_mass list0.
exists v; split=> //.
have geo := aer_excess_domain_tube geom.
have [_ [_ [_ [_ [_ [integral [station [proper _]]]]]]]] := geo.
have metric := aer_contact_interior_reference_metric (aer_excess_domain_reference geom).
have [C3 [M0 [_ cm dc dm]]] := aer_chart_derivatives sys0.
have cp := aer_chart_compact_image sys0 (aer_excess_domain_compact geom) ka.
have ps : support `<=` S.
  by move=> _ [z qz <-]; exact (norm_coordinate_backward_membership sys0 (@ka _ qz)).1.
have lip := @aer_excess_projection R m n S U W A phi psi V k tube M0 C3 j sys0 dc dm
  jp (aer_excess_domain_convex geom) (aer_excess_domain_regular geom)
  (aer_excess_domain_high geom) metric (aer_excess_domain_width geom) K ka
  (aer_excess_domain_thin geom kn wide).2.
have fit := @aer_excess_region_patch R n m curved j q k kappa S U W A K
  phi psi Xi D V P rho p0 h y l T0 Z DZ x geom near0 s s1.
exact (@aer_flux_matches R n m U V p P S support (aer_tube_open tube) integral station
  proper cp ps lip.2 d0 q g (patch0 s) u tol delta v fit vol dd
  (aer_excess_configuration_majority list0)).
Qed.

Hypotheses (chart : sys) (cutoff : cut) (flat : curved = false -> k = 0)
  (on : forall z0, mdist centre z0 <= 1 -> f z0 = 1).

(** Source for [aer_excess_domain_cover]: blueprint ex:barrier
    and eq:ex:rough-height. The clipped distance at a
    matched point is below the clipping scale. *)
Theorem aer_excess_domain_cover :
    0 < low -> 0 < I -> 0 < h2 -> 1 <= b -> 8*P2*q.+1%:R < H2*(h2/2)^+2 ->
    tol <= l*(price0/2) -> price0/2 <= s ->
    uniq L -> (size L <= q)%N -> mom L t <= 2*b*I -> cover.
Proof.
move=> pos0 ip hp b1 big small room uq count cap.
have sp := real_exponential_positive laws t.
have pp : 0 < P2 by rewrite mulr_gt0 ?ltr0n ?exprn_gt0.
have hh := mulr_gt0 pos0 (mulr_gt0 (@aer_charge_normalisation R m)
  (real_exponential_positive laws (-(9/2)))).
have [v [vol fibres]] := aer_excess_domain_fibre.
have vp := lt_le_trans (mulr_gt0 pos0 (exprn_gt0 m (mulr_gt0 lp sp))) vol.
have size0 : ((size L).+1%:R : R) <= q.+1%:R by rewrite ler_nat.
have bound := le_lt_trans (ler_wpM2l (mulr_ge0 (ler0n R 8) (ltW pp)) size0) big.
have [mw gn _ _] := @aer_excess_domain_tests R n m curved j q k kappa S U W A K
  phi psi tube Xi D V P rho p0 h y l T0 Z DZ C M E0 F1 C2 x f eta df
  geom chart cutoff 0 s sp.
have [_ _ _ it] := @aer_excess_domain_moment R n m curved j q k kappa S U W A K
  phi psi tube Xi D V P rho p0 h y l T0 Z DZ C M E0 F1 C2 x f eta df
  geom chart cutoff kn flat L t uq.
have floor := @aer_excess_region_floor R n m curved j q k kappa S U W A K
  phi psi Xi D V P rho p0 h y l T0 Z DZ x f geom near0 on
  s low v sp s1 (ltW pos0) vol.
exact (@aer_excess_coverage R d0 q X weight s l (kernel s) g (region0 s) u tol
  v H2 P2 h2 b I (mom L t) L mw sp lp pp b1 ip vp hh hp bound small room gn floor
  fibres uq it cap).
Qed.
End ExcessDomainFibre.
