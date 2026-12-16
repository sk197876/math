(** OpenAI (2026), Section 5. The mass and energy on the unit patch. *)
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
  ExcessMomentRate ContactDomination ContactProbability ContactChart NearHitGaussian.
From Federer Require Import MonotoneDaniellIntegralUP FunctionLatticeUP
  NormMetricScaleContinuity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessCharges.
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
Variables (geom : domain) (chart : sys) (cutoff : cut).
Local Notation lp := (aer_excess_domain_radius geom).
Local Notation ck := (aer_gaussian_compact chart).
Local Notation cf := (aer_chart_cutoff_continuous cutoff).
Local Notation values := (aer_cutoff_values cutoff).
Local Notation setting := (aer_excess_domain_tube geom).

(** Source for [aer_excess_domain_averages]: blueprint
    eq:ex:moment-derivative and eq:ex:radial-bound.
    Keep the bundle integrals in physical coordinates
    and write their values on the unit patch. *)
Theorem aer_excess_domain_averages a s : 0 < s ->
    int (fun z => pull (gg s) z*aer_tube_tilt tube z) (val0 (push tilt) (gg s)) /\
    int (fun z => pull (bulk s) z*en z) (energy (bulk s)) /\
    int (fun z => pull (edge s) z*en z) (energy (edge s)) /\
    int (pull (high a s)) (val0 (push (coord nu)) (high a s)) /\
    int (pull (edge s)) (val0 (push (coord nu)) (edge s)).
Proof.
move=> sp.
have [_ maps _] := @aer_separation_transport_domain R m y l lp K
  (aer_excess_domain_compact geom) (aer_excess_domain_room geom).
have eqn mu0 := @aer_separation_transport_coordinates R n m y l phi psi K K1 mu0 maps.
rewrite -(eqn nu) -(eqn (proj (aer_tube_tilt tube)))
  -(eqn (proj (@aer_tube_weight R n m S U Xi D curved))).
exact (@aer_excess_chart_averages R m n S W A1 K1 phi1 psi1 C M E0 F1 l d chart
  k U tube Xi D curved V P setting centre a s 1 f eta df sp cutoff).
Qed.

(** Source for [aer_excess_domain_mass]: blueprint
    eq:ex:moment-derivative. The Gaussian mass includes
    the fixed reference density. *)
Theorem aer_excess_domain_mass s : 0 < s ->
    int (pull (gg s)) (val0 (push (coord nu)) (gg s)).
Proof.
move=> sp.
have [_ maps _] := @aer_separation_transport_domain R m y l lp K
  (aer_excess_domain_compact geom) (aer_excess_domain_room geom).
rewrite -(@aer_separation_transport_coordinates R n m y l phi psi K K1 nu maps).
have fo z (out : ~ K1 z) := (aer_cutoff_outside cutoff out).1.
exact (@aer_excess_chart_mass R m n S W A1 K1 phi1 psi1 C M E0 F1 l d chart
  k U tube Xi D curved V P setting (gg s) (aer_local_gaussian_test centre s ck cf fo).1
  (fun z out => ltac:(by rewrite /aer_local_gaussian (fo z out) mul0r))).
Qed.

Hypotheses (jp : (2 <= j)%N) (mt : is_measure tau) (rt : is_radon_measure tau)
  (off : forall z, ~ patch z -> f z = 0 /\ eta z = 0).
Local Notation shift0 := (fun z : ZZ => inc z-shift).
Local Notation kernel := (fun s z => @aer_gaussian R YY x s m (inc z)).
Local Notation cz := (@compact_metric_subset_whole R YY cell
  (@aer_contact_cube_compact R m period)).

Local Lemma excess_charges_scalar (u v w r : R) :
    0 <= v -> 0 <= w -> `|u|+v+w <= r -> u <= r /\ v <= r.
Proof.
move=> vn wn hi; have := ler_norm u; have := normr_ge0 u; split; lra.
Qed.

(** Source for [aer_excess_domain_charges]: blueprint
    eq:ex:maximiser-bounds and eq:ex:moment-derivative.
    The mass estimate has an additive area term. Both
    the mass error and tilt have zero such term. *)
Theorem aer_excess_domain_charges s : 0 < s ->
    [ /\ mass s <= G0 s, tilt0 s <= G0 s & area s <= Lm+G0 s ].
Proof.
move=> sp.
have pp : 0 < price by rewrite invr_gt0 exprn_gt0 //; exact lp.
have ll : 0 < Lm by rewrite mulr_gt0 ?ltr0n ?exprn_gt0 //.
have out z (nz : ~ patch z) := (@off z nz).1.
destruct (data0 geom) as [mn [rn [mh [rh [tv mp pr mq rq]]]]].
have [tn cn body small /andP[_ high0]] := @aer_excess_unit_tests R m price
  (push (coord nu)) (push (coord Ha)) (push rho) (push tilt) (push ref)
  q%:R pp mn rn mh rh mp pr mq rq x (ler0n R q) tv mt rt s f sp cf values out.
have [first second] := excess_charges_scalar tn cn
  (le_trans body (le_trans small high0)).
split=> //.
have bound := @aer_excess_domain_area R n m curved j q k kappa S U W A K
  phi psi tube Xi D V P rho p0 h y l T0 Z DZ geom Lm jp (lexx _).
have cap := @aer_excess_unit_mass R m price (push (coord nu)) (push tot)
  Lm pp mn rn mt rt ll bound x s sp.
apply: (le_trans _ cap).
have cs : continuous (fun z : ZZ => f (shift0 z)) by
  move=> z; exact (@continuous_comp ZZ Y line shift0 f z
    (@aer_excess_shift_continuous R m z) (@cf _)).
have cp : continuous (kernel s : ZZ -> line).
  move=> z; exact (@continuous_comp ZZ YY line inc (@aer_gaussian R YY x s m) z
    (@metric_subset_inclusion_continuous R YY cell z)
    (@aer_gaussian_kernel_continuous R m x s _)).
have cg : continuous (fun z : ZZ => (f (shift0 z)*kernel s z : line)).
  by move=> z; exact (@continuousM R ZZ (fun y0 => f (shift0 y0)) (kernel s) z
    (cs z) (cp z)).
have [mm [rm _]] := @aer_contact_placed_laws R m 0 1 price ltr01 pp (push (coord nu))
  mn rn.
have point0 z : f (shift0 z)*kernel s z <= kernel s z :=
  ler_piMl (ltW (aer_gaussian_positive x m sp (inc z))) (andP (values _)).2.
have bound0 := monotone_daniell_integral_monotone (radon_value_daniell mm rm)
  (aer_contact_test cz cg) (aer_contact_test cz cp) point0.
move: bound0.
by rewrite (@aer_excess_shifted R m price pp x (push (coord nu)) s f mn rn cf out).
Qed.
End ExcessCharges.
