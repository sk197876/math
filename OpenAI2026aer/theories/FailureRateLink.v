(** OpenAI (2026), Lemma 7.2. A common error for all pairs of neighbouring centres. *)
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureChartData InwardAffine InwardSignedEstimate ChartVariation ContactInterior FailureGraphControl FailureGraph FailureSplitRoom FailureChartCell FailureChordChart FailureChordWeight ChartPullback InwardDual CompactPatchTest InwardLocalTest InwardChartMass FailureChartFacts CoordinateGradient FailureGraphCompact MassExcess CountIntegral TubeMoments InnerRestriction WeightedImage FailureSplitWeight TotalVariation RadialField VariationContinuity FailureChordRadius FailureChordGraph FailureChordField FailureChordSurface RadialWeights FailureChordMass FailureChordTilt FailureHorizontalContinuous FailureHorizontalDefect FailureOutwardBounds FailureRateRadii FailureRadialLengths FailureSignedRadial FailureSignedSize FailureChordEstimate FailureRadialMass FailureRadialScalar FailureMoments FailureRateChart FailurePath FailureOutwardHeight FailureOutwardFamily FailureRateFamily FailureRatePassage FailureRadialEndpoints FailureRadialPrices FailureHeightFunction FailurePassage FailureRateStep FailureChordGeometry FailureChain.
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
Section FailureRateLink.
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
Local Notation delta := ((1:R)/4096).
Local Notation alpha := (delta/1024).
Local Notation beta := (8* delta).
Local Notation in0 := (alpha* ell).
Local Notation out0 := (beta* ell).
Local Notation vol := ((Q%:R+1)* euclidean_unit_ball_volume R m*2^+m).
Variables (C0 s b A eps e u u1 d : R).
Local Notation top := (vol* C0^+2*(b^+2* ell^+2)* ell^+m).
Local Notation outer := (A* b^+2* ell^+m).
Local Notation pc := ((n%:R+8)* k^+2).
Hypotheses (es : ell <= s) (yy : N m y <= s) (fy : N l (f y) <= s)
  (integral : is_local_integral_varifold V)
  (start : @aer_failure_bounds R m l p q U V Q (512* s))
  (hh : 0 <= h <= 1/2) (hb : h = C0* b)
  (pay : forall z, core 66 z -> (charge (cell z (ell/8)) <= outer%:E)%E)
  (available : @aer_failure_signed_size R m Q j0 A t0 e u1)
  (le : ell <= u1) (be : 0 < b <= u1) (lb : ell^+j0 <= b)
  (law : @aer_failure_radial_rule R m n k C A (vol* C0^+2) alpha eps e u)
  (us : 0 < ell <= u) (one : ell <= 1)
  (ds : 0 <= d <= u) (d1 : d <= 1) (dx : h <= d* alpha).

Local Notation price := (@aer_failure_radial_constant R m).
Local Notation scale := (b^+2* ell^+2).
Local Notation small i := (cell i (delta* ell/384)).
Variables (Z0 : X m -> R) (B0 L : R).
Hypotheses (values : @aer_failure_height_function R m l p q f y ell U V delta Z0)
  (ap : 0 <= A) (bp : 0 <= B0) (en : 0 <= eps)
  (al : A/alpha^+m <= L) (bl : B0/alpha^+m <= L) (pl : price <= L).
Variables (order : nat) (D0 : R).
Hypotheses (kp : 1 <= k) (order3 : (3 <= order)%N) (geom : patch order k)
  (d0 : 0 <= D0 <= 1) (jf : jet (disk 80) f order 1 D0) (mf : minimal (disk 80) f)
  (inner : forall z, core 66 z ->
    (charge (small z) <= (B0*(Z0 z/ell^+2)* ell^+m)%:E)%E).

(** Source for [aer_failure_rate_link]: blueprint ce:failed,
    eq:ce:limitfrequency. The tangent field and the compact
    disc are chosen at the second centre. The constants in
    the differential inequalities are uniform on the disc. *)
Theorem aer_failure_rate_link :
    @aer_failure_link R m m%:R (8*1024) L (core 66) Z0 (delta* ell) (eps* scale) scale.
Proof.
move=> x z xx zz near.
have [Z [Y [field tang agree grad [normal radial ck ks far]]]] :=
  @aer_failure_chord_geometry R m l T p q frame f y ell U V P0 G0 k Q kappa C t0 h
    tube Xi P sigma ep ctrl facts z zz order D0 kp order3 geom d0 jf mf.
exact (@aer_failure_rate_step R m l T p q frame f y ell U V P0 G0 k Q j0 C t0 h
  tube Xi P sigma ep ctrl facts z zz Z Y field tang agree grad normal radial ck ks far C0
  s b A eps e u u1 d es yy fy integral start hh hb (@pay z zz) available le be lb
  law us one ds d1 dx Z0 B0 L values ap bp en al bl pl x (@inner z zz) xx near).
Qed.
End FailureRateLink.
