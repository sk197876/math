(** OpenAI (2026), Proposition 7.4. Transfer of the failed-ball tests to geodesic coordinates *)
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
From Federer Require Import LipschitzUP HomInnerCoordinates.
From OpenAI2026aer Require Import InwardControlChart InwardCentreDomain InwardSignedCentre
  CollarInterval CentreExclusion CentreRegularity FailedBalls RegularityStatement
  FailureTent CentreData TensorDerivative.
From OpenAI2026aer Require Import InwardLocalSeparation.
From Federer Require Import InnerNormInequalities.
From OpenAI2026aer Require Import TubeTilt.
From Federer Require Import NormBoundedLinearTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardFailedTransfer.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation HN := (inner_metric_space
  (hom_inner_productP hB hB (@coordinate_basisP R n))).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation NT := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation Jac := (@euclidean_linear_jacobian R m n m).
Variable k : R.
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).
Variables (S U : set X) (tube : @aer_nearest_tube R n m S U k)
  (Xi : E -> J) (D : E -> H)
  (V : set (bundle U) -> \bar R) (P : E -> H).
Local Notation p := (point S).
Local Notation weight := (@local_varifold_weight R n m U V).

Variables (horizontal phi : X -> Y) (failures : set (Y * R)) (a0 b0 c : R) (j : nat).
Local Notation foot := (fun x : X => horizontal (p x)).
Local Notation coord := (fun x : X => phi (p x)).
Local Notation pos := (fun z : bundle U => pt (set_val z)).
Local Notation len := (fun z : bundle U => N (pos z-p (pos z))).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation s := (fun y => (NT (phi y))^+2).


(** Source for [aer_inward_graph_separation]: blueprint ce:weights,
    between eq:ce:witness and eq:ce:payingweights. The smaller
    test balls lie in the horizontal coordinates of the graph.
    They are centred near the horizontal coordinate of the
    footpoint. Their radii allow for distortion by both changes
    of coordinates. *)
Definition aer_inward_graph_separation :=
  exists d : R, 0 < d /\ forall x y ell,
    U x -> NT (foot x) < d -> failures (y,ell) ->
    NT (y-foot x) < ell -> aer_tent failures (foot x) <= 2*ell -> ell <= d ->
    forall w, NT (foot x-w) <= 16*(a0*ell) -> exists A : set (bundle U),
      ((c*ell^+m)%:E <= V A)%E /\
      forall l, A l -> [ /\ NT (foot (pos l)-w) <= a0*ell/4,
        b0*ell^+j <= len l & tilt l <= 1/2 ].

(** Source for [aer_inward_change_bound]: blueprint ce:weights.
    The two parametrisations have Lipschitz constant at most
    two, as do their inverses. *)
Lemma aer_inward_change_bound (h g : X -> Y) (f : Y -> X) (A : set Y) :
  is_metric_lipschitz_bound A f 2 ->
  is_metric_lipschitz_bound S g 2 ->
  (forall y, S y -> A (h y) /\ f (h y) = y) ->
  forall y z, S y -> S z -> NT (g y - g z) <= 4*NT (h y - h z).
Proof.
move=> lip bound inverse y z sy sz.
have [ay ey] := inverse _ sy.
have [az ez] := inverse _ sz.
have l := lip.2 _ _ ay az.
have r := bound.2 _ _ sy sz.
rewrite ey ez !inner_metric_distanceE in l.
rewrite !inner_metric_distanceE in r.
by lra.
Qed.

Variables (g : Y -> X) (D0 : set Y).
Hypotheses (a0p : 0 < a0)
  (sep : aer_inward_graph_separation)
  (at0 : D0 0) (od : open D0) (img : g @` D0 = S)
  (cancel0 : forall z, D0 z -> phi (g z) = z)
  (centre : horizontal (g 0) = 0)
  (to_graph : forall y z, S y -> S z -> NT (horizontal y-horizontal z) <= 4*NT (phi y-phi z))
  (to_chart : forall y z, S y -> S z -> NT (phi y-phi z) <= 4*NT (horizontal y-horizontal z)).

(** Source for [aer_inward_failed_transfer]: blueprint ce:weights.
    For the scales selected by the witness lemma all the test
    centres belong to the smaller chart. Map them back to the
    graph and transfer the sets of varifold points, preserving
    both their mass and the displacement and tilt bounds. *)
Theorem aer_inward_failed_transfer :
  @aer_inward_local_separation R n m U V S k s tube horizontal phi failures a0 b0 c j.
Proof.
have [d [dp pick]] := sep.
have [e [ep enter]] := (norm_domain_interior_neighbourhood GT D0 0).2
  ((inner_norm_openP hA D0).1 od 0 at0).
have initial : S (g 0) by rewrite -img; exists 0.
pose q := Num.min (d/4) (Num.min (e/2) (8*(a0*d))).
have qp : 0 < q by rewrite /q !lt_min !divr_gt0 ?mulr_gt0.
exists q; split=> // r /andP[rp rq] x y ell ux small fy near deep scale.
move: rq; rewrite /q !le_min=> /andP[rd /andP[re ra]].
have sx := aer_tube_range tube ux.
have low : NT (coord x) < r.
  rewrite ltNge; apply/negP=> rev.
  have le : (NT (coord x))^+2 < r^+2 := small.
  by move: le; rewrite ltNge (lerXn2r 2 (ltW rp) (inner_norm_nonnegative hA _) rev).
have hit : NT (foot x) < d.
  have le := @to_graph _ _ sx initial.
  rewrite centre (@cancel0 _ at0) !subr0 in le.
  by lra.
have size : ell <= d.
  by rewrite -(ler_pM2l a0p); lra.
move=> w close.
have dw : D0 w.
  have tri := inner_norm_triangle hA (coord x) (-(coord x-w)).
  rewrite inner_normN opprB addrCA subrr addr0 in tri.
  have inside : NT w < e by lra.
  by have := enter _ inside; rewrite add0r.
have sw : S (g w) by rewrite -img; exists w.
have hw : NT (foot x - horizontal (g w)) <= 16*(a0*ell).
  have le := @to_graph _ _ sx sw; rewrite (@cancel0 _ dw) in le.
  by lra.
have [B1 [mass law]] := pick x y ell ux hit fy near deep size _ hw.
exists B1; split=> // l al.
have [ok large little] := law _ al.
split=> //.
have le := @to_chart _ _ (aer_tube_range tube (set_valP l)) sw.
rewrite (@cancel0 _ dw) in le.
apply: le_trans le _.
by rewrite mulrC -ler_pdivlMr.
Qed.
End InwardFailedTransfer.
