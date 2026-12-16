(** OpenAI (2026), Lemma 7.2. The radial field at a fixed centre on the graph. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom Bilinear HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact EuclideanBallVolume MeasureBasic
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureChartData InwardAffine InwardSignedEstimate ChartVariation ContactInterior FailureGraphControl FailureGraph FailureSplitRoom FailureChartCell FailureChordChart FailureChordWeight ChartPullback InwardDual CompactPatchTest InwardLocalTest InwardChartMass FailureChartFacts CoordinateGradient FailureGraphCompact MassExcess CountIntegral TubeMoments InnerRestriction WeightedImage FailureSplitWeight TotalVariation RadialField VariationContinuity FailureChordRadius FailureChordGraph FailureChordField FailureChordSurface.
From Federer Require Import LipschitzUP NormMetricScaleContinuity HausdorffClosedCoverAgreement
  BorelRegularMeasureUP CompactSupportFunctionUP RealNormUP NormMetric.
From Federer Require Import CompactSupportFunctionLattice MeasureAlmostBasic
  RealSubsetIntegralGraph RestrictedIntegralIdentity MeasureSubsetIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureChordGeometry.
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
Local Notation tilt := (aer_tube_tilt tube).
Local Notation D := (proj tilt).
Local Notation Lambda := (proj (ref Xi)).
Local Notation charge := (fun A => (sigma A + (D (psi @` A) + Lambda (psi @` A)))%E).
Local Notation cell z L := (cb m (T1 z) L).
Local Notation core t := (cb m y (t* ell)).
Local Notation mass := (aer_mass_excess S0 nu Ha Q%:R).
Local Notation crowd z r := (F @^-1` cb n (g z) r).
Local Notation raw z r w b :=
  (is_measure_integral (measure_restrict V0 (crowd z r)) (real_total_integrand w) b%:E).
Hypotheses (ep : 0 < ell) (ctrl : @aer_failure_graph_control R m l p q f y ell)
  (facts : @aer_failure_chart_facts R m l p q f y ell U V P0 G0 k Q kappa C t0 h
    tube Xi P sigma).
Local Notation ch := (aer_failure_facts_coordinates facts).
Local Notation geo := (aer_failure_facts_selection facts).
Variable z : X m.
Local Notation c := (g z : X n).
Local Notation tau := (@allard_finite_tangent_projector R n m S0).
Local Notation rho x := (N n (x-c)).
Local Notation T2 := (fun x : X n => (rho (p0 x))^+2).
Local Notation dist := (fun x : X n => rho (p0 x)).
Local Notation dir := (fun y : X n => (rho y)^-1 *: tau y (y-c)).
Local Notation v := (fun x : X n => P x (dir (p0 x))).
Local Notation Tan x := (norm_tangent_cone (N n) S0 x).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation G1 Y := (@aer_horizontal_test R n m S0 Y).
Local Notation box := (g @` cb m z ell : set (X n)).
Hypothesis zz : core 66 z.

(** Source for [aer_failure_chord_geometry]: blueprint ce:failed,
    eq:ce:limitidentities. The tangent field, the compact
    part of the graph and the derivative of the squared
    radius do not depend on the radius of the test. *)
Theorem aer_failure_chord_geometry d B :
    1 <= k -> (3 <= d)%N -> patch d k -> 0 <= B <= 1 ->
    jet (disk 80) f d 1 B -> minimal (disk 80) f ->
    exists (Z : E n -> E n) (Y : E n -> H), [ /\
      is_norm_class_one_field (N n) (N n) setT Z Y,
      (forall x, S0 x -> Tan x (Z x)),
      (forall x, S0 x -> Z x = tau x (x-c)),
      (forall x r, S0 x -> rho x <= r -> ON (G1 Y x-tau x) <= k^+2* r^+2) &
      [ /\ forall x r, S0 x -> rho x <= r -> N n (x-c-tau x (x-c)) <= k* r* rho x,
        @aer_squared_radius R n U0 T2 dist v,
        compact box, box `<=` S0 &
        forall r, 0 < r <= ell -> forall x, S0 x -> ~ box x -> r^+2 <= (rho x)^+2 ] ].
Proof.
move=> kp d3 geom small jf mf.
have ext := @aer_failure_chord_surface R m l T p q frame f y ell P0 G0 k d
  ep ch ctrl geom.
have quad := @aer_failure_chord_graph R m l T p q frame f y ell ep d B
  (aer_tube_manifold tube) d3 small jf mf z.
have estimate x (sx : S0 x) := @quad x zz sx.
have [Z [Y [field tang agree grad]]] := @aer_failure_chord_field R n m S0 c
  k U0 tube Xi geo.2.1 kp ext estimate.
have [ck ks contains] := @aer_failure_graph_compact R m l p q f y ell ep ctrl
  z ell zz (ler_peMl (ltW ep) (ler1n R 4)).
exists Z,Y; split=> //; split=> //.
- move=> x r sx near.
  exact (@aer_failure_chord_normal R n m S0 c k kp estimate x r sx near).
- exact (@aer_failure_chord_projected R n m S0 c k U0 tube P geo.2.2.2.2.2.2.2.2).
move=> r /andP[rp re] x sx out.
have low : ell <= rho x.
  rewrite leNgt; apply/negP=> hi; exact (out (contains x sx (ltW hi))).
exact (lerXn2r 2 (ltW rp) (inner_norm_nonnegative _ _) (le_trans re low)).
Qed.
End FailureChordGeometry.
