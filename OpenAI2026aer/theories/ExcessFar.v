(** OpenAI (2026), Section 5. The transition part of the tilt. *)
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
From Federer Require Import SummableRealArithmetic.
From OpenAI2026aer Require Import ContactDomination FibreSelection NormalList.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessFar.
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
Local Notation B0 := (C2*(k*4)).
Local Notation Cg := (@aer_gaussian_error_constant R m n k B0).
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

Variables (qp : (0 < q)%N) (u : 'I_q -> Z0) (r s : R).
Local Notation out := (@aer_contact_far_set R n m S U d0 Z1 q qp u r).
Local Notation chi := (@CharacteristicFunction.value R X1 out).
Local Notation far := (@aer_contact_far_measure R n m k S U tube V K phi psi
  d0 Z1 q qp u r).
Local Notation e := (aer_tube_tilt tube).
Local Notation e0 := (fun z => chi z*e z).
Local Notation b := (val0 (push far) (gg s)).
Local Notation b0 := (val0 (push tilt) (gg s)).

(** Source for [aer_excess_domain_far]: blueprint
    eq:ct:separated-estimate and eq:ex:transition.
    The set of far heights lies in the physical
    bundle. The cutoff and Gaussian lie in the unit
    coordinates. The two projections give the same
    integral after the change of variables. *)
Theorem aer_excess_domain_far :
    0 <= k -> (curved = false -> k = 0) -> domain -> sys -> cut -> 0 < s ->
    [ /\ 0 <= b <= b0, forall z, 0 <= e0 z,
      forall z, r < aer_list_distance qp u (g (pos z)) -> e0 z = e z &
      int (fun z => pull (gg s) z*e0 z) b ].
Proof.
move=> kn flat geom chart cutoff sp.
have lp := aer_excess_domain_radius geom.
have geo := aer_excess_domain_tube geom.
have [D1 frame] := aer_excess_domain_frame geom kn flat.
have ck := aer_gaussian_compact chart.
have ka := aer_gaussian_domain chart.
have sys0 := aer_gaussian_coordinates chart.
have [ck0 maps _] := @aer_separation_transport_domain R m y l lp K
  (aer_excess_domain_compact geom) (aer_excess_domain_room geom).
have eqn mu0 := @aer_separation_transport_coordinates R n m y l phi psi K K1 mu0 maps.
have [[mp [pr _]] [_ [[mf [rf _]] sub]]] :=
  @aer_contact_far_height_laws R n m k S U tube Xi D curved V P W A1 K1 phi1 psi1
    geo sys0 ck ka d0 W S Z1 D1 (2*k) frame q qp u r.
have cf := aer_chart_cutoff_continuous cutoff.
have fo z (nz : ~ K1 z) := (aer_cutoff_outside cutoff nz).1.
have kv := aer_local_gaussian_test centre s ck cf fo.
have gn z : 0 <= gg s z := mulr_ge0 (andP (aer_cutoff_values cutoff z)).1
  (ltW (aer_gaussian_positive centre m sp z)).
have it := @aer_contact_far_height_test R n m k S U tube Xi D curved V P W A1 K1
  phi1 psi1 geo sys0 ck ka d0 W S Z1 D1 (2*k) frame q qp u r (gg s) kv.1.
pose G0 := measure_pushforward base
  (measure_restrict (measure_with_density V (real_total_integrand e)) out).
have law := @CharacteristicFunction.laws R X1 out.
split.
- change (0 <= val0 (push (coord G0)) (gg s) <= b0).
  rewrite -(eqn G0) -(eqn (proj e)).
  apply/andP; split; first exact (radon_value_nonnegative mf rf kv gn).
  exact (aer_contact_test_order mf rf mp pr sub (conj kv gn)).
- move=> z; apply: mulr_ge0; last exact (aer_tube_tilt_nonnegative tube z).
  case: (pselect (out z))=> hz.
  + by rewrite (characteristic_on_set law hz) ler01.
  by rewrite (characteristic_off_set law hz).
- by move=> z hz; rewrite (characteristic_on_set law (hz : out z)) mul1r.
change (int (fun z => pull (gg s) z*(chi z*e z)) (val0 (push (coord G0)) (gg s))).
rewrite -(eqn G0).
move: it; congr (is_measure_integral _ (real_total_integrand _) _).
by apply: funext=> z; rewrite mulrA.
Qed.

(** Source for [aer_excess_transition]: blueprint eq:ex:transition.
    A singleton needs no transition term. *)
Theorem aer_excess_transition (multi : bool) :
    0 <= k -> (curved = false -> k = 0) -> domain -> sys -> cut -> 0 < s ->
    let H0 := if multi then b else 0 in
    let e1 := if multi then e0 else fun _ => 0 in
    [ /\ 0 <= H0 <= b0, forall z, 0 <= e1 z,
      forall z, multi -> r < aer_list_distance qp u (g (pos z)) -> e1 z = e z &
      int (fun z => pull (gg s) z*e1 z) H0 ].
Proof.
move=> kn flat geom chart cutoff sp.
have [/andP[bn bt] tn agree it] := aer_excess_domain_far kn flat geom chart cutoff sp.
case: multi=> H0 e1.
- split=> //; first by rewrite /H0 bn bt.
  by move=> z _; exact (agree z).
split=> //; first by rewrite /H0 lexx (le_trans bn bt).
have geo := aer_excess_domain_tube geom.
have zero := @real_total_integral_scale R X1 V geo.2.2.2.2.2.1.1.1 _ _ 0 it.
rewrite mul0r in zero.
move: zero; congr (is_measure_integral _ (real_total_integrand _) _).
by apply: funext=> z; rewrite mul0r mulr0.
Qed.
End ExcessFar.
