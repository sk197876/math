(** OpenAI (2026), Lemma 7.2. The restriction of the tube over the smaller graph disk. *)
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
  ProjectionMass ReferenceWeight SelectionChart BaseDistance InwardChartRadius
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureWindowPlacement FailureWindowFit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureWindowLocal.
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

Variables (d : nat) (k r h : R).
Hypotheses (ep : 0 < ell) (d3 : (3 <= d)%N)
  (geom : patch d k) (ow : open W) (hf : @aer_failure_window_fit R m l p q f y ell U V r h)
  (small : h <= 1/8).
Local Notation tube := (aer_failure_patch_nearest geom).
Local Notation cut := (@aer_failure_graph_trim R m l T p q frame f y ell ep).

(** Source for [aer_failure_window_local]: blueprint ce:failed
    and st:setting. Restriction leaves each nearest point
    over the smaller disk unchanged. *)
Lemma aer_failure_window_local :
    @aer_nearest_tube R n m S0 U0 k /\
    forall x, U0 x -> p0 x = pn x.
Proof.
rewrite cut; split; first exact (@aer_inward_open_tube R n m S U1 W k tube ow).
by move=> x ox; exact (@aer_inward_open_nearest R n m S U1 W k tube x ox).2.
Qed.

(** Source for [aer_failure_window_carrier]: blueprint ce:failed
    and eq:st:proper. The carrier is compact in the larger tube. *)
Lemma aer_failure_window_carrier x :
    U0 x -> measure_support mu x -> K x.
Proof.
move=> [ux wx] sx.
apply: (aer_failure_patch_support geom ux).
- by move: wx; rewrite /preimage /= subr0.
have price := aer_failure_window_height hf ux sx.
have paid := ler_wpM2r (ltW ep) small.
rewrite div1r [(_)^-1*ell]mulrC in paid.
exact (le_trans price paid).
Qed.

(** Source for [aer_failure_window_selection]: blueprint ce:failed.
    Use properness on the support. No condition on fibres over
    the boundary of the larger disk is needed. *)
Theorem aer_failure_window_selection :
    is_local_integral_varifold V -> variation U = 0%E ->
    exists Xi : E n -> J, exists P,
      aer_selection_tube k S0 Xi (fun _ => 0) true V0 P /\
      forall z, S0 z -> aer_mean_field Xi z = 0.
Proof.
move=> integral stationary.
have reg := @critical_submanifold_lower_class R n m d 3 S d3
  (aer_failure_patch_manifold geom).
have [ck ku] := aer_failure_patch_compact geom.
have [Xi [tensor bound mean der]] := aer_failure_patch_tensor geom.
have [P test] := @aer_glued_tube R n m k S U1 W U tube V ow
  (aer_failure_window_domain hf) integral stationary K Xi (fun _ => 0)
  ck ku aer_failure_window_carrier reg tensor der bound.
exists Xi,P; rewrite cut; split=> //.
by move=> z [sz _]; exact (mean _ sz).
Qed.
End FailureWindowLocal.
