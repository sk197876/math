(** OpenAI (2026), Proposition 7.3. The change from one dyadic scale to the next *)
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
From OpenAI2026aer Require Import GluedLayers.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedUpdate.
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
Local Notation good := (@aer_glued_fit_centre R m s t).
Local Notation matches := (@aer_glued_overlap R m Y NY gy A s k p C t F).
Hypotheses (oa : (forall u, A u -> norm_domain_interior N A u)) (small : 0 < s <= 1)
  (inside : forall x, A x -> N x <= s/4)
  (cp : 0 < C) (kp : 0 < K)
  (lip : forall y z, t y-t z <= N (y-z))
  (part : forall n, @aer_glued_partition R m k (r n) K (Idx n) (v n)).
Hypothesis match0 : matches.


(** Source for [aer_glued_update]: blueprint ce:center.
    Refine a cell only when the tent at its centre is at
    most half the finer radius. Keep the existing graph on
    the other cells. *)
Definition aer_glued_update n :=
  mix n.+1 (fun w y => if t w <= r n.+1/2 then F n.+1 w y-average n y else 0).

(** Source for [aer_glued_update_bound]: blueprint ce:center,
    the overlap estimate in the differentiated gluing identity.
    Both scales of the partition contribute a fixed factor. *)
Lemma aer_glued_update_bound n :
  jet A (aer_glued_update n) k (r n.+1) (factor (factor (err n))).
Proof.
have /andP[rp rs] := aer_glued_radius_positive (andP small).1 n.
have ep : 0 < err n by rewrite mulr_gt0 // exprn_gt0.
have nn : 0 <= factor (err n) by rewrite !mulr_ge0 ?exprn_ge0 ?ltW.
have pos : 0 < r n.+1 by rewrite aer_scale_radius_step divr_gt0.
have le : 0 < r n.+1 <= r n by rewrite pos aer_scale_radius_step /=; lra.
rewrite /aer_glued_update.
apply: (@aer_glued_mix_bound R m Y NY gy (Idx n.+1) (v n.+1) k (r n.+1) K
  (part n.+1) A _ (factor (err n)) pos kp nn).
move=> x ax.
have [here sub open0] := @aer_glued_cell R m A s oa small n x ax.
exists (cell n x); split=> // w mem.
have [_ near _ _] := part n.+1 x.
have close := near w mem.
rewrite aer_scale_radius_step in close.
case active0: (t w <= r n.+1/2).
- have active : t w <= r n.+1/2 := active0.
  have gw : good n.+1 w.
    split=> //.
    have tri := inner_norm_triangle hA (w-x) x; rewrite subrK in tri.
    by move: (@inside x ax); lra.
  have local0 := @aer_glued_average_difference R m Y NY gy A s k p C K t F Idx v
    oa small inside cp kp lip part match0 n n.+1 x w (or_intror erefl) ax gw
    (ltac:(by lra)) (ltac:(by rewrite aer_scale_radius_step in active; lra)).
  exact (aer_glued_jet_monotone local0 le nn (lexx _)).
have zero := @aer_glued_jet_zero R E Y N NY GN gy (cell n x) k (r n.+1) open0.
by apply: (aer_glued_jet_monotone zero); rewrite ?pos ?lexx.
Qed.

(** Source for [aer_glued_update_identity]: blueprint ce:center.
    On a smaller ball all finer cells participate. There the
    correction is exactly the difference of the two averages. *)
Lemma aer_glued_update_identity n x :
  t x <= r n.+1/4 -> forall y, cell n.+1 x y ->
  aer_glued_update n y = average n.+1 y-average n y.
Proof.
move=> tx y [_ close].
have rp := (andP (aer_glued_radius_positive (andP small).1 n.+1)).1.
rewrite (@aer_glued_mix_minus R m Y (Idx n.+1) (v n.+1) k (r n.+1) K
  (part n.+1) (F n.+1) (average n) y).
rewrite /aer_glued_update /aer_glued_mix.
apply: eq_big_seq=> w mem.
have [_ low _ _] := part n.+1 y.
have tri := inner_norm_triangle hA (w-y) (y-x); rewrite addrA subrK in tri.
change (is_true (N (y-x) < r n.+1/16)) in close.
have act : t w <= r n.+1/2 by move: (low w mem) (lip w x); lra.
by rewrite act.
Qed.

(** Source for [aer_glued_partial]: blueprint ce:center.
    The initial average and the successive refinements give
    the graph with a positive lower bound on the cell size. *)
Fixpoint aer_glued_partial (n : nat) : E -> Y :=
  if n is m0.+1 then fun y => aer_glued_partial m0 y + aer_glued_update m0 y
  else average 0%N.

(** Source for [aer_glued_partial_identity]: blueprint ce:center.
    At a point whose tent is small enough the graph equals
    the average at the current radius in a neighbourhood. *)
Lemma aer_glued_partial_identity n x :
  t x <= r n/4 -> forall y, cell n x y ->
    aer_glued_partial n y = average n y.
Proof.
elim: n=> // n ih tx y [ay near].
have ep := (andP (aer_glued_radius_positive (andP small).1 n)).1.
have low : t x <= r n/4 by rewrite aer_scale_radius_step in tx; lra.
have prev : cell n x y.
  split=> //.
  change (is_true (N (y-x) < r n.+1/16)) in near.
  change (is_true (N (y-x) < r n/16)).
  by rewrite aer_scale_radius_step in near; lra.
change (aer_glued_partial n y + aer_glued_update n y = average n.+1 y).
by rewrite (ih low y prev) (@aer_glued_update_identity n x tx y (conj ay near)) addrC subrK.
Qed.
End GluedUpdate.
