(** OpenAI (2026), Lemma 7.2. The charge in the parameter domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact
  TangentConeUP MeasureUP MeasureIntegralUP MeasurePushforward
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic MeasureSupport.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalVarifoldOpenRestriction.
From Federer Require Import BorelFunctionBasic.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative NearestTube
  ProjectionMass ReferenceWeight TubeTilt SelectionChart BaseDistance InwardChartRadius
  ChartCoordinates InwardDistance InwardDistancePatch InwardDistanceBounds.
From Federer Require Import CoveringFamilyUP MeasureRestriction.
From Allard Require Import AllardLocalLimitStationary.
From Federer Require Import MetricDensities PositiveMetricDensityCarrier MeasureAlmostUP
  InnerNearestUP InnerConvex InnerNormTopologyAdapters NormRegularityLocal NormRegularityOperations.
From Federer1959 Require Import NearestPointDisplacements.
From Allard Require Import AllardLocalIntegralDensity.
From Federer Require Import InnerNormInequalities MeasureSupportLaws.
From OpenAI2026aer Require Import FailureTent InitialInfluence TentGeometry CurvaturePower.
From OpenAI2026aer Require Import OpenTube BorelJacobian ChartRestriction InwardOpenSurface LiftCurvature.
From Allard Require Import AllardLocalFirstVariation.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame ComparisonOrthogonalChart.
From Federer Require Import CriticalManifoldClassLaws EuclideanSubmanifoldUP
  EuclideanRectangularAdjoint NormLinearDomainLaws InnerClosedBallConvex MetricClosedBalls.
From OpenAI2026aer Require Import GluedGraphCoordinates GluedJet GluedMinimal GluedProper
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureChartData InwardAffine InwardSignedEstimate ChartVariation ContactInterior.
From OpenAI2026aer Require Import FailureChartFacts FailureWindowFit FailureGraphControl
  FailurePairs TiltBlock ShapeTrace.
From Federer Require Import TensorUP Bilinear LipschitzUP.
From Federer Require Import MeasureBasic EuclideanBallVolume BorelFamilyBasic
  BorelRegularMeasureUP RadonBorelRegularity RadonSupport RadonMeasureUP.
From OpenAI2026aer Require Import CountIntegral WeightedImage BundleIntegrals
  TotalVariation MassVariation ContactCombination ContactFarChart CompactCoordinates
  FailureChartRoom.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitCharge.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Hypothesis frame : mk2_8_2_projections T p q.
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Variables (f : E m -> E l) (y : X m) (ell : R).
Local Notation g := (@aer_glued_graph R m l p q 0 f).
Local Notation hor := (fun z : X n => (p (z-0) : X m)).
Local Notation vert := (fun z : X n => (q (z-0) : X l)).
Local Notation gap := (fun z : X n => N l (vert z-f (hor z))).
Local Notation disk t := (@metric_open_ball R (X m) y (t* ell)).
Local Notation S := (g @` disk 79 : set (X n)).
Local Notation S0 := (g @` disk 72 : set (X n)).
Local Notation pn := (@federer1959_nearest_point R n (closure S)).
Local Notation p0 := (@federer1959_nearest_point R n (closure S0)).
Local Notation W := (hor @^-1` disk 72).
Local Notation U1 := (@aer_failure_window R m l p q y (f y) (76* ell) (ell/2)).
Local Notation U0 := (U1 `&` (pn @^-1` W)).
Local Notation K := (@aer_failure_carrier R m l p q y (f y) (74* ell) (ell/4)).
Local Notation cyl r := (@aer_cylinder R m l 0 p q r).
Local Notation patch := (@aer_failure_graph_patch R m l p q f y ell).
Local Notation H := (Hom (E n) (E n)).
Local Notation J := (Hom (E n) H).

Variable U : set (X n).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation V0 := (@allard_local_open_restrict R n m U U0 V).
Local Notation mu0 := (@local_varifold_weight R n m U0 V0).
Local Notation variation := (@allard_local_total_first_variation R n m U V).
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation minimal := (@aer_glued_minimal R m l T p q frame).
Variables (P0 G0 : Hom (E m) (E m)) (k : R).
Local Notation A0 := (disk 72).
Local Notation T0 := (@aer_inward_affine R (E m) y P0).
Local Notation T1 := (@aer_inward_inverse R (E m) y G0).
Local Notation chi := (fun z : X n => T1 (hor z)).
Local Notation psi := (fun x : X m => g (T0 x)).
Local Notation dom := (T0 @^-1` A0 : set (X m)).
Local Notation cb d := (@metric_closed_ball R (X d)).
Local Notation K0 := (cb m 0 (70* ell)).
Local Notation data := (@aer_failure_chart_data R m l p q f y ell P0 G0 k).
Local Notation bundle := (@metric_subset R GB (pi @^-1` U0)).
Local Notation F := (fun z : bundle => p0 (pi (set_val z))).
Local Notation proj w := (measure_pushforward F (measure_with_density V0 (real_total_integrand w))).
Local Notation nu := (measure_pushforward p0 mu0).
Local Notation Ha := (@hausdorff_measure R (X n) m).
Local Notation ref Xi := (@aer_tube_weight R n m S0 U0 Xi (fun _ => 0) true).
Variables (Q : nat) (kappa C t0 h : R).
Variables (tube : @aer_nearest_tube R n m S0 U0 k)
  (Xi : E n -> J) (P : E n -> H) (sigma : set (X m) -> \bar R).
Local Notation D := (proj (aer_tube_tilt tube)).
Local Notation Lambda := (proj (ref Xi)).

Local Notation ob d := (@metric_open_ball R (X d)).
Local Notation pos := (fun z : bundle => pi (set_val z)).
Local Notation len := (fun x : X n => N n (x-p0 x)).
Local Notation E0 := (fun z : bundle => (len (pos z))^+2).
Local Notation foot := (fun z : bundle => chi (F z)).
Local Notation mass := (measure_pushforward foot
  (measure_with_density V0 (real_total_integrand E0))).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation grow := ((Q%:R+1)*omega*2^+m).
Hypotheses (ep : 0 < ell) (ctrl : @aer_failure_graph_control R m l p q f y ell)
  (facts : @aer_failure_chart_facts R m l p q f y ell U V P0 G0 k Q kappa C t0 h
    tube Xi P sigma).
Local Notation ch := (aer_failure_facts_coordinates facts).
Local Notation geo := (aer_failure_facts_selection facts).
Local Notation coord r :=
  (measure_pushforward (chi : X n -> X m) (measure_restrict r (psi @` K0))).
Local Notation total := (@aer_contact_total R (X m) sigma (coord D) (coord Lambda)).
Local Notation chart := (aer_failure_chart_system ch).
Local Notation charge := (fun Z => (sigma Z + (D (psi @` Z) + Lambda (psi @` Z)))%E).

(** Source for [aer_failure_split_charge]: blueprint ce:failed.
    Use the restriction of the energy to the compact
    chart before passing to parameters. *)
Theorem aer_failure_split_charge :
    [ /\ is_measure total,
      (forall z t, measure_measurable total (cb m z t)) &
      forall Z, Z `<=` K0 -> total Z = charge Z ].
Proof.
destruct (aer_failure_facts_variation facts) as [mn [rn [mh [rh tv]]]].
have [cq qa] := aer_failure_chart_compact ch.
destruct (@aer_contact_chart_energy_laws R n m k S0 U0 tube Xi (fun _ => 0) true V0 P
    W dom K0 chi psi geo chart cq qa setT (open_borel_set openT)) as [[mp [rp _]] [[mc [rc _]] _]].
have mt := aer_contact_total_measure (aer_total_measure tv) mp mc.
have rt := aer_contact_total_radon (aer_total_measure tv) (aer_total_radon tv) mp rp mc rc.
split=> //.
- move=> z t.
  exact (borel_regular_borel_measurable mt (radon_borel_regular mt rt)
    (closed_borel_set (@metric_closed_ball_closed R (X m) z t))).
by move=> Z sub; rewrite /aer_contact_total !(aer_compact_coordinate_mass chart qa)
  (setIidr sub) -addeA.
Qed.

(** Source for [aer_failure_split_tilt]: blueprint ce:failed.
    The energy on the enlarged cell pays for all
    exceptions to the tilt threshold. *)
Lemma aer_failure_split_tilt a r :
    0 < r -> cb m a (128*r) `<=` K0 ->
    (D (psi @` ob m a (4*r)) <= total (cb m a (128*r)))%E.
Proof.
move=> rp room.
have integral := geo.2.2.2.2.2.1.
destruct (aer_failure_facts_variation facts) as [mn [rn [mh [rh tv]]]].
have md := @aer_weighted_image_measure R bundle (X n) V0 integral.1.1 F _
  (aer_tube_tilt_nonnegative tube).
have ml := @aer_weighted_image_measure R bundle (X n) V0 integral.1.1 F _
  (@aer_tube_weight_nonnegative R n m S0 U0 Xi (fun _ => 0) true).
have [_ _ eqn] := aer_failure_split_charge.
rewrite (eqn _ room).
have sub : psi @` ob m a (4*r) `<=` psi @` cb m a (128*r).
  move=> _ [z hz <-]; exists z=> //; apply: (le_trans (ltW hz)).
  by lra.
apply: (le_trans (measure_mono md sub)).
pose Z := cb m a (128*r).
have hi : (D (psi @` Z) <= D (psi @` Z)+Lambda (psi @` Z))%E
  by exact: leeDl (measure_nonnegative ml _).
apply: (le_trans hi).
exact: leeDr (measure_nonnegative (aer_total_measure tv) _).
Qed.

(** Source for [aer_failure_split_thin]: blueprint ce:failed.
    All derivative estimates needed for the configuration
    theorem hold in the same chart. *)
Lemma aer_failure_split_thin :
    0 <= k -> k*ell <= 1/512 -> h <= 1 ->
    (forall z, dom z -> k*N m z <= 1/6) /\
    (forall x, (U0 `&` measure_support mu0) x -> k*N n (x-p0 x) <= 1/16).
Proof.
move=> kn small hn.
have [_ _ bound _] := @aer_failure_parameter_room R m y ell P0 G0
  (aer_failure_chart_change ch) (aer_failure_chart_lower ch) (aer_failure_chart_upper ch) ep.
split.
- move=> z az; apply: (le_trans (ler_wpM2l kn (ltW (bound _ az)))).
  by rewrite mulrCA; lra.
move=> x [ux sx].
apply: (le_trans (ler_wpM2l kn (aer_failure_facts_height facts ux sx))).
apply: (le_trans (ler_wpM2l kn (ler_wpM2r (ltW ep) hn))).
by rewrite mul1r; lra.
Qed.
End FailureSplitCharge.
