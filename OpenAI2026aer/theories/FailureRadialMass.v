(** OpenAI (2026), Lemma 7.2. Uniform second moments on the closed discs. *)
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
From Federer Require Import MetricDensities PositiveMetricDensityCarrier MeasureAlmostUP MeasureAlmostBasic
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureGraphControl MeanHeightBound MeanHeightSup IntegralCauchy FailureHeightDisk FailureHeightBound FailureHeightPrice.
From Federer Require Import RadonSupport.
From OpenAI2026aer Require Import FailureLocalMass FailureHeightMass MeanHeightAverage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureRadialMass.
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
Variables (Q : nat) (s H0 : R).
Hypotheses (ep : 0 < ell) (es : ell <= s)
  (yy : N m y <= s) (fy : N l (f y) <= s)
  (ctrl : @aer_failure_graph_control R m l p q f y ell)
  (integral : is_local_integral_varifold V)
  (start : @aer_failure_bounds R m l p q U V Q (512* s))
  (var : allard_local_varifold V0)
  (small : 0 <= H0 <= ell/2)
  (height : forall x, U0 x -> measure_support mu0 x -> N n (x-p0 x) <= H0).
Local Notation vol := ((Q%:R+1)*omega*2^+m).
Local Notation second z r B := (is_measure_integral (measure_restrict V0 (crowd z r))
  (real_total_integrand (fun v => (len v)^+2)) B%:E).

(** Source for [aer_failure_radial_mass]: blueprint ce:failed,
    after eq:ce:limits. The tube above the half disc is contained
    on the support in the ambient ball of radius ell. *)
Theorem aer_failure_radial_mass z r I0 :
  core 66 z -> 0 < r <= ell/2 -> measure_measurable V0 (crowd z r) ->
  second z r I0 -> I0 <= vol*H0^+2* ell^+m.
Proof.
move=> zz /andP[rp r1] md raw.
have mid : core 72 z.
  have le : 66* ell <= 72* ell by rewrite ler_pM2r // ler_nat.
  exact (le_trans zz le).
have hn := (andP small).1.
have plus : 0 < H0+r by apply: lt_le_trans rp _; rewrite lerDr.
have total : H0+r <= 1* ell.
  apply: le_trans (lerD (andP small).2 r1) _.
  by rewrite -splitr mul1r.
have big : 0 < (1:R) <= 512 by rewrite ltr01 ler1n.
have bound := @aer_failure_local_bound R m l T p q frame f y ell U V Q s
  ep es yy fy ctrl integral start z (H0+r) 1 mid plus total big.
rewrite expr1n mulr1 in bound.
have mass := le_trans (@aer_failure_height_mass R m l p q f y ell U V z r H0 var
  height) bound.
have fin : V0 (crowd z r) \is a fin_num.
  rewrite ge0_fin_numE; last exact (measure_nonnegative var.1 _).
  exact (le_lt_trans mass (ltry _)).
have le : fine (V0 (crowd z r)) <= vol* ell^+m by rewrite -lee_fin (fineK fin).
have ci := aer_restricted_constant var.1 md (sqr_ge0 H0) fin.
rewrite [vol*H0^+2]mulrC -[leRHS]mulrA.
apply: le_trans _ (ler_wpM2l (sqr_ge0 H0) le).
apply: (aer_real_integral_le_ae (measure_restrict_is_measure var.1 _) raw ci).
apply: (measure_null_subset var.1 _ (radon_support_complement_null var.1 var.2))
  => u [_ bad] su.
have [xu sx] := @aer_bundle_support R n m U0 V0 var u su.
apply: bad.
exact (lerXn2r 2 (inner_norm_nonnegative (IP n) _) hn (@height _ xu sx)).
Qed.

Variables (P : E n -> H).
Hypotheses (range0 : forall x, U0 x -> S0 (p0 x))
  (proper : @aer_proper_on_support R n m U0 V0 p0 S0)
  (dp : is_norm_class_one_field (N n) (N n) U0 p0 P).

(** Source for [aer_failure_radial_raw]: blueprint eq:ce:limitidentities.
    Use the bound H0 = C b ell and the normalisation b squared
    times ell squared. There is no factor depending on r. *)
Theorem aer_failure_radial_raw z r C b :
  core 66 z -> 0 < r <= ell/2 -> H0 = C*b* ell ->
  measure_measurable V0 (crowd z r) /\
  exists I0, second z r I0 /\ I0 <= vol*C^+2*(b^+2* ell^+2)* ell^+m.
Proof.
move=> zz rr cap.
have wide : r <= 4* ell.
  apply: le_trans (andP rr).2 _.
  by rewrite ler_pdivrMr ?ltr0n // -mulrA [ell*2]mulrC mulrA -natrM ler_pMl // ler1n.
have [md [I0 raw]] := @aer_failure_height_disk R m l p q f y ell U V P ep ctrl
  range0 var proper dp z r zz wide.
split=> //; exists I0; split=> //.
have paid := @aer_failure_radial_mass z r I0 zz rr md raw.
by rewrite cap !exprMn -!mulrA in paid; rewrite -!mulrA.
Qed.
End FailureRadialMass.
