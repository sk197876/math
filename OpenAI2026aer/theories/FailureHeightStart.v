(** OpenAI (2026), Lemma 7.2. A positive lower bound at a point of failure. *)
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureGraphControl MeanHeightBound MeanHeightSup IntegralCauchy FailureHeightWitness FailureHeightNormal FailureHeightPrice FailureHeightFunction FailureWindowFit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureHeightStart.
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
Variables (Q d : nat) (s H0 : R).
Hypotheses (mp : (0 < m)%N) (ep : 0 < ell) (es : ell <= s)
  (yy : N m y <= s) (fy : N l (f y) <= s)
  (ctrl : @aer_failure_graph_control R m l p q f y ell)
  (integral : is_local_integral_varifold V)
  (start : @aer_failure_bounds R m l p q U V Q (512* s))
  (geom : patch d k) (context : geo)
  (zero : forall z, S0 z -> aer_mean_field Xi z = 0)
  (small : 0 <= H0 <= ell) (thin : 4* k* H0 <= 1)
  (height : forall x, U0 x -> measure_support mu0 x -> N n (x-p0 x) <= H0).
Local Notation cost := ((Q%:R+1)* omega*2^+m).
Local Notation vol := (cost*2^+m).
Variables (r : R) (Z : X m -> R).
Local Notation hfun := (@aer_failure_height_function R m l p q f y ell U V r Z).
Local Notation cost0 := (price (r/8) vol).
Hypotheses (rr : 0 < r <= 1/2) (scale : 32* bend*((r/8)* ell)^+2 <= 1)
  (values : hfun).

(** Source for [aer_failure_height_start]: blueprint ce:failed,
    after eq:ce:limits. Failure of the vertical bound forces
    a lower bound at one centre of the physical disk. *)
Theorem aer_failure_height_start b h :
    0 < b -> 0 < cost0 -> h <= r/4 ->
    @aer_failure_window_fit R m l p q f y ell U V (512* s) h ->
    (forall x, U0 x -> p0 x = pn x) ->
    (forall x, U0 x -> (measure_support mu0 x <-> measure_support mu x)) ->
    (exists x, [ /\ measure_support mu x, cyl (512* s) x, disk 64 (hor x) & b* ell < gap x ]) ->
    exists z, core 66 z /\ (1/(4* cost0))*(b^+2* ell^+2) <= Z z.
Proof.
move=> bp cp low win point sup fail.
have one : r <= 1.
  by apply: le_trans (andP rr).2 _; rewrite div1r invf_le1 ?ltr0n ?ler1n.
have [z [a [zz sa near high]]] := @aer_failure_height_witness R m l T p q frame
  f y ell U V k (512* s) h b d ep ctrl geom win point sup r low one fail.
have bound := @aer_failure_height_normal R m l T p q frame f y ell U V k tube Xi P Q d
  s H0 mp ep es yy fy ctrl integral start geom context zero small thin height
  r Z rr scale values z a zz sa near.
exists z; split=> //.
have paid : N n (a-p0 a)^+2*1 <= cost0* Z z by rewrite mulr1.
have le := aer_failure_height_seed cp ltr01 bp ep high paid.
by rewrite divr1 in le.
Qed.
End FailureHeightStart.
