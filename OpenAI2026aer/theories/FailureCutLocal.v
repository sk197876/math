(** OpenAI (2026), Lemma 7.2. The tilt measure on a disk of the graph. *)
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureGraphControl MeanHeightBound MeanHeightSup IntegralCauchy InwardCutCost InwardCutoffProfile InwardCutLocal FailureBaseCompact.
From Federer Require Import NormSectionShearUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureCutLocal.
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
Local Notation ob d := (@metric_open_ball R (X d)).
Local Notation cb d := (@metric_closed_ball R (X d)).
Local Notation core t := (cb m y (t* ell)).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation bundle := (@metric_subset R GB (pi @^-1` U0)).
Local Notation pos := (fun z : bundle => pi (set_val z)).
Local Notation foot := (fun z : bundle => p0 (pos z)).
Local Notation len := (fun z : bundle => N n (pos z-foot z)).
Local Notation base z u := (cb n (g z) u).
Local Notation crowd z u := (foot @^-1` base z u).
Variables (k : R) (tube : @aer_nearest_tube R n m S0 U0 k)
  (Xi : E n -> J) (P : E n -> H).
Local Notation geo := (aer_selection_tube k S0 Xi (fun _ => 0) true V0 P).
Local Notation second z r B := (is_measure_integral (measure_restrict V0 (crowd z r))
  (real_total_integrand (fun v => (len v)^+2)) B%:E).
Local Notation bend := (aer_mean_height_coefficient m%:R k 0).
Local Notation price t M := (2*(1+M)/(omega* t^+m)).
Local Notation proj w := (measure_pushforward foot
  (measure_with_density V0 (real_total_integrand w))).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation ref := (@aer_tube_weight R n m S0 U0 Xi (fun _ => 0) true).
Local Notation tau := (fun A => (proj tilt A + proj ref A)%E).
Local Notation closed0 z r := (S0 `&` base z r).
Local Notation HN := (inner_metric_space
  (hom_inner_productP (IP n) (IP n) (@coordinate_basisP R n))).
Local Notation dn := (@aer_normal_derivative R n m S0 (fun _ => 0)).
Variables (w dw : R -> R) (M : R).
Local Notation cost1 := (aer_inward_cut_cost m%:R k 0 (16* M)).

Hypotheses (ep : 0 < ell)
  (ctrl : @aer_failure_graph_control R m l p q f y ell)
  (context : geo) (zero : forall z, S0 z -> aer_mean_field Xi z = 0)
  (profile : aer_inward_profile w dw M).

(** Source for [aer_failure_mean_zero]: blueprint
    eq:ce:physicalparameters. Both terms involving the
    curvature of the mean field vanish identically. *)
Lemma aer_failure_mean_zero x :
    S0 x -> N n (aer_mean_field Xi x)+`|(dn x : HN)| = 0.
Proof.
move=> sx.
have nil : dn x = 0.
  rewrite /aer_normal_derivative /=; apply: hom_ext=> v.
  by rewrite (linB (hom_eval_linear _)) hom_compE !hom_zeroE (lin0 (hom_linear _)) subrr.
by rewrite (@zero x sx) nil inner_norm0 normr0 add0r.
Qed.

(** Source for [aer_failure_cut_local]: blueprint ce:failed,
    eq:ce:limits. Use the cut-off in the normal test and
    estimate the integral over the support above the
    doubled disk. The set on the left can be any Borel
    subset of the inner ball. *)
Theorem aer_failure_cut_local z r b B (A : set (X n)) :
    core 66 z -> 0 < r <= 1 -> r <= 2* ell ->
    4* k* b <= 1 -> borel_set A -> (forall y0, A y0 -> N n (y0-g z) <= r) ->
    (forall x, U0 x -> measure_support mu0 x -> N n (p0 x-g z) <= 2* r ->
      N n (x-p0 x) <= b) ->
    (mu0 (base z (2* r+b)) <= B%:E)%E ->
    (tau A <= (cost1*(b/r)^+2* B)%:E)%E.
Proof.
move=> zz rr small thin ba near height mass.
have size : 2* r <= 4* ell by lra.
have ck := @aer_failure_base_compact R m l p q f y ell ep ctrl z (2* r) zz size.
have outer u (su : S0 u) (le : N n (u-g z) <= 2*r) : closed0 z (2*r) u.
  by split=> //; rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE.
have high x (cx : (U0 `&` measure_support mu0) x) (sx : closed0 z (2*r) (p0 x)) :
    N n (x-p0 x) <= b /\ N n (aer_mean_field Xi (p0 x))+`|(dn (p0 x) : HN)| <= 0*b.
  split.
  - apply: (@height x cx.1 cx.2).
    by move: sx.2; rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE.
  by rewrite (aer_failure_mean_zero sx.1) mul0r.
exact (@aer_inward_cut_local R n m S0 U0 k tube Xi (fun _ => 0) true V0 P
  (leq_addr l m) context w dw M 0 r b r (g z) profile (lexx _) rr (lexx _) thin
  A (closed0 z (2* r)) ba ck (@subIsetl _ _ _) near outer high B mass).
Qed.
End FailureCutLocal.
