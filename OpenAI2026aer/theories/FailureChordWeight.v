(** OpenAI (2026), Lemma 7.2. The radial test for the signed estimate. *)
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureChartData InwardAffine InwardSignedEstimate ChartVariation ContactInterior FailureGraphControl FailureGraph FailureSplitRoom FailureChartCell FailureChordChart RadialKernel RadialWeights InwardSignedWeight FailureRadialWeight ChartPullback.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureChordWeight.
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
Variables (z : X m) (r : R).
Local Notation rho x := (N n (psi x-g z)).
Hypotheses (ep : 0 < ell) (ch : data)
  (ctrl : @aer_failure_graph_control R m l p q f y ell)
  (near : N m (z-y) <= 66* ell).
Variables (a : R).
Local Notation phi x := (a* aer_phi 4 r ((N n (x-g z))^+2)).
Local Notation w := (fun x : X m => phi (psi x)).
Local Notation area := (psi @` K0 : set (X n)).
Local Notation test := (aer_chart_lift chi psi K0 w).
Hypotheses (rp : 0 < r) (rr : 2* r <= ell/32).

(** Source for [aer_failure_chord_weight]: blueprint ce:failed,
    eq:ce:limitsign. Normalise all radial tests by one
    constant on the interval used for a single step. *)
Lemma aer_failure_chord_weight :
    0 < a <= 1 -> 16* a*(ell/32) <= r ->
    aer_inward_signed_weight (T1 z : X m) (ell/32) w.
Proof.
move=> aa cap.
have small : r <= ell/2 by move: ep rr; lra.
exact (@aer_failure_radial_weight R (X m) (fun x => rho x) (T1 z) r (ell/32) a
  rp (divr_gt0 ep (ltr0n R 32)) aa rr cap
  (fun x => inner_norm_nonnegative (IP n) _)
  (@aer_failure_chord_lower R m l T p q frame f y ell P0 G0 k z ch ctrl)
  (fun x y0 => @aer_failure_chord_upper R m l p q f y ell P0 G0 k z r ep ch ctrl near
    x y0 small)).
Qed.

(** Source for [aer_failure_chord_image]: blueprint ce:failed,
    eq:ce:limitsign. Every point of the surface at distance
    at most r from the centre lies in the compact graph. *)
Lemma aer_failure_chord_image x :
    S0 x -> N n (x-g z) <= r -> area x.
Proof.
move=> hx near0.
have inv := aer_inward_inverseK y (aer_failure_chart_change ch).
have equal : psi (chi x) = x.
  move: hx=> [u du eqn]; rewrite -eqn /= (aer_failure_graph_origin ctrl u).1.
  by rewrite inv.
exists (chi x)=> //.
have small : r <= ell/2 by move: rr ep; lra.
apply: (@aer_failure_chart_cell R m l p q f y ell P0 G0 k ep ch z r near small).
have low := @aer_failure_chord_lower R m l T p q frame f y ell P0 G0 k z ch ctrl (chi x).
rewrite equal in low.
change (is_true (mdist (T1 z : X m) (chi x) <= 4* r)).
by move: rp; lra.
Qed.

(** Source for [aer_failure_chord_lift]: blueprint ce:failed,
    eq:ce:limitsign. The lift and the radial function agree
    on the whole surface, including outside the compact disk. *)
Theorem aer_failure_chord_lift x :
    S0 x -> test x = phi x.
Proof.
move=> sx.
case: (pselect (area x))=> [ax|out].
- rewrite (aer_chart_lift_on chi w ax).
  move: sx=> [u du eqn].
  by rewrite -eqn /= (aer_failure_graph_origin ctrl u).1
    (aer_inward_inverseK y (aer_failure_chart_change ch)).
rewrite (aer_chart_lift_off chi w out).
have far : r <= N n (x-g z).
  rewrite leNgt; apply/negP=> low; exact (out (aer_failure_chord_image sx (ltW low))).
have hi := lerXn2r 2 (ltW rp) (inner_norm_nonnegative (IP n) _) far.
by rewrite (@aer_phi_outside R 4 r _ isT rp hi) mulr0.
Qed.
End FailureChordWeight.
