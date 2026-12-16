(** OpenAI (2026), Proposition 7.3. Overlap between successive partitions *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp finmap classical_sets functions cardinality reals topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerNorm InnerMetric InnerNormInequalities FiniteCoordinates RealMetricBackground
  MetricClosedBalls CoveringFamilyUP TruncatedComplementDistanceUP
  TruncatedComplementDistanceSealed OpenCoverClearanceUP OpenCoverClearanceSealed
  FedererCoverRadius LipschitzRadiusOverlap EuclideanPartitionOverlapNeighborhood.

From Federer Require Import RealNormUP HilbertFormCompactness ContinuousMultilinearUP
  ContinuousMultilinearSealed ContinuousMultilinearNorm NormDifferentialUP
  NormHigherDifferentialUP NormRegularity FiniteFamilySumUP NormPartitionUnityUP
  CompactSupportFunctionUP EuclideanPartitionBallCoverUP EuclideanPartitionFamilyUP
  EuclideanSmoothPartition.
From OpenAI2026aer Require Import GluedCover GluedJet.
From Federer Require Import NormLinearDomainLaws.
From OpenAI2026aer Require Import GluedJetSum GluedPartition.
From Federer Require Import NormOpenDomainLaws NormRegularityOperations InnerConvex
  CompleteMetricUP NormMetric.
From OpenAI2026aer Require Import GluedMix GluedSeries GluedGeometric DescentScale.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedLayers.
Variables (R : realType) (m : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hA).
Local Notation N := (inner_norm hA).
Local Notation ob := (@metric_open_ball R X).
Local Notation E := (R_n R m).
Local Notation GN := (inner_norm_real_norm hA).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation ga := (scalar_absolute_value_norm R).
Variables (Y : lmodType R) (NY : Y -> R) (gy : is_real_norm NY).
Local Notation jet := (@aer_glued_jet R E Y N NY GN gy).
Variables (A : set X) (s : R) (k p : nat) (C K : R) (t : X -> R).
Variables (F : nat -> X -> E -> Y) (Idx : nat -> X -> {fset X}) (v : nat -> X -> X -> R).
Local Notation r := (aer_scale_radius 2 s).
Local Notation mix n := (@aer_glued_mix R m Y (Idx n) (v n)).
Local Notation average n := (mix n (F n)).
Local Notation cell n x := (A `&` [set z | N (z-x) < r n/16]).
Local Notation region n u := (A `&` [set z | N (z-u) < r n]).
Local Notation factor D := (129^+m*(2^+k*(K*D))).
Local Notation err n := (C*(r n)^+p).


(** Source for [aer_glued_fit_centre]: blueprint ce:center.
    Choose a fit whenever the first failed radius cannot yet
    have been passed. The half-radius margin leaves room for
    the partition on both adjacent scales. *)
Definition aer_glued_fit_centre (t : X -> R) (n : nat) (u : X) :=
  N u <= s /\ t u <= r n/2.

Local Notation good := (aer_glued_fit_centre t).

(** Source for [aer_glued_overlap]: blueprint ce:fit,
    eq:ce:overlap. Only neighbouring scales are needed. We
    use the coarser radius also in the derivative bounds for
    the difference. *)
Definition aer_glued_overlap :=
  forall n i, (i = n \/ i = n.+1) -> forall u w,
    good n u -> good i w -> N (u-w) <= r n ->
    jet (region n u) (fun y => F i w y-F n u y) k (r n) (err n).

Hypotheses (oa : (forall u, A u -> norm_domain_interior N A u)) (small : 0 < s <= 1)
  (inside : forall x, A x -> N x <= s/4)
  (cp : 0 < C) (kp : 0 < K)
  (lip : forall y z, t y-t z <= N (y-z))
  (part : forall n, @aer_glued_partition R m k (r n) K (Idx n) (v n)).

(** Source for [aer_glued_cell]: blueprint ce:center.
    Work on the part of the ball inside the final domain. *)
Lemma aer_glued_cell n x :
  A x -> [ /\ cell n x x, cell n x `<=` A &
    forall u, cell n x u -> norm_domain_interior N (cell n x) u ].
Proof.
move=> ax; split.
- split=> //.
  by rewrite /= subrr (real_seminorm_zero GN.1) divr_gt0 //
    (andP (aer_glued_radius_positive (andP small).1 n)).1.
- by move=> y [ay _].
move=> y [ay near].
exact (norm_domain_intersection_interior (@oa y ay)
  (@norm_open_ball_domain_interior R E N GN x (r n/16) y near)).
Qed.

(** Source for [aer_glued_neighbour]: blueprint ce:center.
    Where the finer correction is active all the coarser
    functions which can occur in the sum are constructed.
    The same argument applies to two fits at the same scale. *)
Lemma aer_glued_neighbour n x w :
  A x -> N (w-x) <= r n/16 -> t w <= r n/4 ->
  forall y, cell n x y -> forall u, u \in Idx n y ->
    [ /\ good n u, N (u-w) <= r n & cell n x `<=` region n u ].
Proof.
move=> ax close tw y [ay near] u mem.
have [_ size _ _] := part n y.
have gap := size u mem.
have /andP[rp rs] := aer_glued_radius_positive (andP small).1 n.
have ux : N (u-x) <= 3*r n/16.
  have tri := inner_norm_triangle hA (u-y) (y-x).
  rewrite addrA subrK in tri.
  change (is_true (N (y-x) < r n/16)) in near; by lra.
have uw : N (u-w) <= r n/4.
  have tri := inner_norm_triangle hA (u-x) (x-w).
  rewrite addrA subrK -[N (x-w)]inner_normN opprB in tri; by lra.
split.
- split.
  + have tri := inner_norm_triangle hA (u-x) x; rewrite subrK in tri.
    by move: (@inside x ax); lra.
  by move: (lip u w); lra.
- by lra.
move=> z [az low]; split=> //.
have tri := inner_norm_triangle hA (z-x) (x-u).
rewrite addrA subrK -[N (x-u)]inner_normN opprB in tri.
change (is_true (N (z-x) < r n/16)) in low.
change (is_true (N (z-u) < r n)); by lra.
Qed.

Hypothesis match0 : aer_glued_overlap.

(** Source for [aer_glued_average_difference]: blueprint ce:center,
    the local comparison with a prescribed fit. Express the
    difference as a weighted sum of differences and apply the
    derivative bound term by term. *)
Theorem aer_glued_average_difference n i x w :
  (i = n \/ i = n.+1) -> A x -> good i w ->
  N (w-x) <= r n/16 -> t w <= r n/4 ->
  jet (cell n x) (fun y => F i w y-average n y) k (r n) (factor (err n)).
Proof.
move=> adj ax gw close tw.
have [here sub open0] := aer_glued_cell n ax.
have same : (fun y => F i w y-average n y) =
    mix n (fun u y => F i w y-F n u y).
  apply: funext=> y.
  exact (@aer_glued_minus_mix R m Y (Idx n) (v n) k (r n) K (part n) (F n) (F i w) y).
rewrite same.
have rp := (andP (aer_glued_radius_positive (andP small).1 n)).1.
have nn : 0 <= err n by rewrite mulr_ge0 ?exprn_ge0 ?ltW.
apply: (@aer_glued_mix_bound R m Y NY gy (Idx n) (v n) k (r n) K (part n)
  (cell n x) (fun u y => F i w y-F n u y) (err n) rp kp nn).
move=> y hy; exists (cell n x); split; first exact hy.
- exact (@subset_refl X _).
- exact open0.
move=> u mem.
have [gu gap into] := @aer_glued_neighbour n x w ax close tw y hy u mem.
exact (aer_glued_jet_restrict (@match0 n i adj u w gu gw gap) into open0).
Qed.
End GluedLayers.
