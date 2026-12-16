(** OpenAI (2026), Lemma 7.2. The radial inequalities on the graph of a failed fit. *)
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureChartData InwardAffine InwardSignedEstimate ChartVariation ContactInterior FailureGraphControl FailureGraph FailureSplitRoom FailureChartCell FailureChordChart FailureChordWeight ChartPullback InwardDual CompactPatchTest InwardLocalTest InwardChartMass FailureChartFacts CoordinateGradient FailureGraphCompact MassExcess CountIntegral TubeMoments InnerRestriction WeightedImage FailureSplitWeight TotalVariation RadialField VariationContinuity FailureChordRadius FailureChordGraph FailureChordField FailureChordSurface RadialWeights FailureChordMass FailureChordTilt FailureHorizontalContinuous FailureHorizontalDefect FailureOutwardBounds FailureRateRadii FailureRadialLengths FailureSignedRadial FailureSignedSize FailureChordEstimate FailureRadialMass FailureRadialScalar FailureMoments.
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
Section FailureRateChart.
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

Variables (Q j0 : nat) (C t0 h : R).
Local Notation kappa := (1/(4* j0%:R)).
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
Variables (Z : E n -> E n) (Y : E n -> H).
Local Notation pair := (hom_inner (IP n) (IP n) (@coordinate_basisP R n)).
Local Notation div t := (pair (Y t) (tau t)).
Local Notation s2 t := ((rho t)^+2).
Local Notation phi r t := (1* aer_phi 4 r (s2 t)).
Local Notation phi0 r t := (1* aer_psi 4 r (s2 t)).
Local Notation m0 r t := (r^+2* phi r t).
Local Notation m1 r t := (phi0 r t* s2 t).
Local Notation err := (fun (r : R) (t : X n) => m0 r t*(div t-m%:R)+phi0 r t*(s2 t-(N n (Z t))^+2)).
Hypotheses (field : is_norm_class_one_field (N n) (N n) setT Z Y)
  (tang : forall x, S0 x -> Tan x (Z x))
  (agree : forall x, S0 x -> Z x = tau x (x-c))
  (grad : forall x r, S0 x -> rho x <= r -> ON (G1 Y x-tau x) <= k^+2* r^+2)
  (normal : forall x r, S0 x -> rho x <= r -> N n (x-c-tau x (x-c)) <= k* r* rho x).

Hypotheses (radial : @aer_squared_radius R n U0 T2 dist v)
  (ck : compact box) (ks : box `<=` S0)
  (far : forall r, 0 < r <= ell -> forall x, S0 x -> ~ box x -> r^+2 <= s2 x).
Local Notation delta := ((1:R)/4096).
Local Notation alpha := (delta/1024).
Local Notation beta := (8* delta).
Local Notation in0 := (alpha* ell).
Local Notation out0 := (beta* ell).
Local Notation pos := (fun z : bundle => pi (set_val z)).
Local Notation w := (fun v : bundle => (N n (pos v-F v))^+2).
Local Notation int a b := (is_measure_integral V0 (real_total_integrand a) b%:E).
Local Notation ht r t := (phi0 r (F t)* w t).
Local Notation ann r t :=
  (1*(2*4)* aer_psi 3 r (s2 (F t))*(s2 (F t)/r^+2)* w t).
Local Notation vol := ((Q%:R+1)* euclidean_unit_ball_volume R m*2^+m).
Variables (C0 s b A eps e u u1 d : R).
Local Notation top := (vol* C0^+2*(b^+2* ell^+2)* ell^+m).
Local Notation outer := (A* b^+2* ell^+m).
Local Notation pc := ((n%:R+8)* k^+2).
Hypotheses (es : ell <= s) (yy : N m y <= s) (fy : N l (f y) <= s)
  (integral : is_local_integral_varifold V)
  (start : @aer_failure_bounds R m l p q U V Q (512* s))
  (hh : 0 <= h <= 1/2) (hb : h = C0* b)
  (pay : (charge (cell z (ell/8)) <= outer%:E)%E)
  (available : @aer_failure_signed_size R m Q j0 A t0 e u1)
  (le : ell <= u1) (be : 0 < b <= u1) (lb : ell^+j0 <= b)
  (law : @aer_failure_radial_rule R m n k C A (vol* C0^+2) alpha eps e u)
  (us : 0 < ell <= u) (one : ell <= 1)
  (ds : 0 <= d <= u) (d1 : d <= 1) (dx : h <= d* alpha).

(** Source for [aer_failure_rate_chart]: blueprint ce:failed,
    eq:ce:limitidentities and eq:ce:limitsign. Apply the
    signed estimate at the same radius as the horizontal
    and normal tests. In the pointwise height bound divide
    by the smallest radius only once. *)
Theorem aer_failure_rate_chart (r A0 M H0 J0 : R) :
    in0 <= r <= out0 ->
    mass (fun t => m0 r t) A0 -> mass (fun t => m1 r t) M ->
    int (fun t => ht r t) H0 -> int (fun t => ann r t) J0 ->
    exists N0 R0, @aer_failure_moments R m%:R (eps*(b^+2* ell^+2)) (A0/r^+m) (H0/r^+m)
      N0 R0 (((2-m%:R)* A0+M)/r^+m) ((J0-m%:R* H0)/r^+m).
Proof.
move=> rr ia im hi ji.
have [_ _ _ _ all0] := aer_failure_rate_radii ep.
have [rs short room] := @all0 r rr.
have rp := (andP rs).1.
have re : r <= ell by have := (andP rs).2; move: ep; lra.
have r1 := le_trans re one.
have pack := aer_failure_facts_selection facts.
have [surf [tensor [dh [_ [curv [var [stationary [proper dp]]]]]]]] := pack.
have height := aer_failure_facts_height facts.
have sz : 0 <= h* ell <= ell/2.
  apply/andP; split; first exact (mulr_ge0 (andP hh).1 (ltW ep)).
  by have bound := ler_wpM2r (ltW ep) (andP hh).2; rewrite mulrAC mul1r in bound.
have hd : h* ell <= d* r.
  apply: le_trans (ler_wpM2r (ltW ep) dx) _.
  by rewrite -[d*alpha*ell]mulrA; exact (ler_wpM2l (andP ds).1 (andP rr).1).
have [meas raw0] := @aer_failure_radial_raw R m l T p q frame f y ell U V Q s (h* ell)
  ep es yy fy ctrl integral start var.1 sz height P
  (fun t ut => aer_tube_range tube ut) proper dp z r C0 b zz rs (congr1 (fun t => t* ell) hb).
have tilt0 := @aer_failure_chord_tilt R m l T p q frame f y ell U V P0 G0 k Q
  kappa C t0 h tube Xi P sigma ep ctrl facts z r outer zz rp short pay.
have bound := (@aer_failure_chord_estimate R m l T p q frame f y ell U V P0 G0 k Q
  kappa C t0 h tube Xi P sigma ep ctrl facts z zz Z Y field agree grad normal
  r (ell/8) outer (introT andP (conj rp r1)) short room (le_refl _) pay).2.
have hl : h <= 1 by have := (andP hh).2; lra.
have sign N0 L0 := @aer_failure_signed_radial R m l T p q frame f y ell U V P0 G0 k Q
  j0 C t0 b A e tube Xi P sigma z u1 h facts hl available (introT andP (conj ep le)) be lb
  zz pay r A0 N0 L0 ctrl rr ia.
exact (@aer_failure_outward_bounds R n m U0 V0 S0 box k c tube var.1 r rp
  Z Y Q%:R ck ks (@far r (introT andP (conj rp re))) field tang agree
  P Xi d (leq_addr l m) surf dp proper stationary tensor dh curv r1
  (fun x ux sx _ => le_trans (@height x ux sx) hd)
  (fun x => @grad x r) radial (aer_failure_facts_minimal facts) (fun x => @normal x r)
  d1 meas A C (vol* C0^+2) alpha eps e u b ell A0 M H0 J0 law (andP be).1 us
  (introT andP (conj (andP rr).1 re)) ds ia im hi ji raw0 tilt0 bound sign).
Qed.
End FailureRateChart.
