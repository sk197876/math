(** OpenAI (2026), Lemma 7.2. Support of the translated test. *)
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
From Federer Require Import MeasureBasic EuclideanBallVolume BorelRegularMeasureUP
  RadonBorelRegularity RadonSupport.
From OpenAI2026aer Require Import CountIntegral WeightedImage BundleIntegrals
  FailureLocalMass FailureSplitRoom FailureSplitWeight.
From Federer Require Import RealNormUP.
From OpenAI2026aer Require Import FailureGraphRoom FailureGraphShift FailureSplitBump.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitRegion.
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
Variables (a : X m) (r r0 : R) (d : nat).
Hypotheses (rp : 0 < r) (room : 128*r <= ell)
  (at0 : N m (T0 a-y) <= 32*ell) (small : h*ell <= r/4)
  (geom : patch d k)
  (hf : @aer_failure_window_fit R m l p q f y ell U V r0 h).
Local Notation cell := (ob m a (4*r)).
Local Notation region := (p0 @^-1` (psi @` cell)).
Local Notation piece := (cb m a (r/2)).
Local Notation c := (T0 a).
Local Notation plane := (fun x : X n => ell^-1 *: (hor x-y)).
Local Notation tn := (ell^-1 *: (c-y)).
Local Notation change := (aer_failure_chart_change ch).
Local Notation aft := (aer_inward_affineK y change).
Local Notation back := (aer_inward_inverseK y change).

(** Source for [aer_failure_split_inner]: blueprint ce:failed.
    Points over the half-ball project horizontally into
    the plateau of the test. *)
Lemma aer_failure_split_inner x :
    U0 x -> measure_support mu0 x -> piece (chi (p0 x)) ->
    region x /\ N m (hor x-c) <= r.
Proof.
move=> ux sx hx.
have [dx eqn] := @aer_failure_split_image R m l p q f y ell P0 G0 k ch ctrl _
  (aer_tube_range tube ux).
split.
- exists (chi (p0 x))=> //; exact (le_lt_trans hx (ltac:(by move: rp; lra) : r/2 < 4*r)).
have close := @aer_failure_split_affine R m l p q f y ell P0 G0 k ch (chi (p0 x)) a.
rewrite back in close.
have bd := @aer_failure_split_horizontal R m l T p q frame x (p0 x).
have high := le_trans bd (le_trans (aer_failure_facts_height facts ux sx) small).
have tri := inner_norm_triangle (IP m) (hor x-hor (p0 x)) (hor (p0 x)-c).
rewrite addrA subrK in tri.
apply: (le_trans tri).
have half : N m (chi (p0 x)-a) <= r/2.
  by rewrite -inner_metric_distanceE metric_sym.
apply: (le_trans (lerD high (le_trans close half))).
by move: rp; lra.
Qed.

(** Source for [aer_failure_split_outer]: blueprint ce:failed.
    A nonzero value of the test on the original
    cylinder forces the point into the smaller tube and
    its footpoint into the configuration ball. *)
Lemma aer_failure_split_outer x :
    measure_support mu x -> cyl r0 x -> N m (hor x-c) < 2*r ->
    U0 x /\ region x.
Proof.
move=> sx cx hx.
have tri := inner_norm_triangle (IP m) (hor x-c) (c-y).
rewrite addrA subrK in tri.
have core0 : N m (hor x-y) <= 66*ell.
  apply: (le_trans tri); apply: (le_trans (lerD (ltW hx) at0)).
  by move: ep room; lra.
have zz : cb m y (66*ell) (hor x) by rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE.
have az : disk 76 (hor x).
  apply: (le_lt_trans zz); by rewrite ltr_pM2r // ltr_nat.
have ux := aer_failure_window_cover hf sx cx az.
have dist : cb n (g (hor x)) (ell/4) x.
  rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE
    (@aer_glued_graph_vertical R m l T p q 0 frame f x).
  apply: (le_trans (le_trans (aer_failure_window_height hf ux sx) small)).
  by move: ep room; lra.
have ox := @aer_failure_graph_room R m l T p q frame f y ell ep ctrl (hor x) d k geom zz
  x dist.
have [dx eqn] := @aer_failure_split_image R m l p q f y ell P0 G0 k ch ctrl _
  (aer_tube_range tube ox).
split=> //; exists (chi (p0 x))=> //.
have inv := @aer_failure_split_inverse R m l p q f y ell P0 G0 k ch c (hor (p0 x)).
rewrite aft in inv.
have disp := @aer_failure_split_horizontal R m l T p q frame x (p0 x).
have high := le_trans disp (le_trans
  (aer_failure_facts_height facts ox ((aer_failure_facts_support facts ox).2 sx)) small).
have tri1 := inner_norm_triangle (IP m) (c-hor x) (hor x-hor (p0 x)).
rewrite addrA subrK -[c-hor x]opprB inner_normN in tri1.
rewrite /cell /metric_open_ball /= inner_metric_distanceE.
apply: (le_lt_trans inv).
apply: (le_lt_trans (ler_wpM2l (ltac:(by rewrite divr_ge0 ?ler0n) : (0:R) <= 101/100)
  (le_trans tri1 (lerD (ltW hx) high)))).
by move: rp; lra.
Qed.

(** Source for [aer_failure_split_cutoff]: blueprint eq:ce:moment.
    Record the support and the value on the half-ball
    for this single translated test. *)
Theorem aer_failure_split_cutoff (delta price : R) h0 :
    r = delta*ell ->
    (forall z : E m, N m z <= 68 ->
      exists u : E m -> R, [ /\ @aer_fit_test R m h0 (fun x => price^-1*u x),
        (forall x, 0 <= u x <= 1),
        (forall x, N m (x-z) <= delta -> u x = 1) &
        forall x, 2*delta <= N m (x-z) -> u x = 0 ]) ->
    exists u : E m -> R,
      [ /\ @aer_fit_test R m h0 (fun x => price^-1*u x),
        (forall x, 0 <= u x <= 1),
        (forall x, U0 x -> measure_support mu0 x -> piece (chi (p0 x)) ->
          region x /\ u (plane x) = 1) &
        forall x, measure_support mu x -> cyl r0 x -> u (plane x) != 0 ->
          U0 x /\ region x ].
Proof.
move=> size0 test.
have pos : 0 < ell^-1 by rewrite invr_gt0.
have bound : N m tn <= 68.
  rewrite (real_seminorm_scale (GN m).1) (gtr0_norm pos) mulrC ler_pdivrMr //.
  by move: at0 ep; lra.
have [u [tu high one zero]] := test _ bound.
have eqn x : N m (plane x-tn) = N m (hor x-c)/ell.
  by rewrite -scalerBr opprB addrA subrK (real_seminorm_scale (GN m).1)
    (gtr0_norm pos) mulrC.
exists u; split=> //.
- move=> x ux sx hx; have [reg close] := aer_failure_split_inner ux sx hx.
  by split=> //; apply: one; rewrite eqn ler_pdivrMr // -size0.
move=> x sx cx nz; apply: aer_failure_split_outer sx cx _.
rewrite ltNge; apply/negP=> far; move: nz.
by rewrite zero ?eqxx // eqn ler_pdivlMr // -mulrA -size0.
Qed.
End FailureSplitRegion.
