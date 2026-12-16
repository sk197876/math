(** OpenAI (2026), Proposition 7.3. The height above the limiting function *)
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
From OpenAI2026aer Require Import GluedUpdate.
From OpenAI2026aer Require Import GluedAverages.
From OpenAI2026aer Require Import GluedPower.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedValue.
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
Variables (A : set X) (s : R) (k p : nat) (C B : R) (t : X -> R).
Variables (F : nat -> X -> E -> Y).
Local Notation r := (aer_scale_radius 2 s).
Local Notation cell n x := (A `&` [set z | N (z-x) < r n/16]).

Variables (f : E -> Y) (D M : R) (j : nat).

(** Source for [aer_glued_power_order]: blueprint ce:center,
    eq:ce:geometry. Larger powers on the unit interval improve
    the bound. *)
Lemma aer_glued_power_order (d : R) (u v : nat) :
  0 <= d <= 1 -> (v <= u)%N -> d^+u <= d^+v.
Proof.
move=> /andP[dp d1] vu; rewrite -[u](subnK vu) exprD.
exact (ler_piMl (exprn_ge0 _ dp) (exprn_ile1 _ dp d1)).
Qed.

(** Source for [aer_glued_value]: blueprint ce:center,
    eq:ce:geometry. Compare the prescribed vertical coordinate
    with the fit at each active scale. Pass to the last scale
    after the order zero estimate for the limit. *)
Lemma aer_glued_value (x : X) (y : Y) :
  (0 < j <= p)%N -> 0 < s <= 1 -> 0 <= D -> 0 <= M ->
  A x -> 0 <= t x <= s/4 ->
  (forall n, t x <= r n/4 ->
     jet (cell n x) (fun z => f z-F n x z) k (r n) (D*(r n)^+p)) ->
  (forall n, t x <= r n/4 -> NY (y-F n x x) <= M*(r n)^+j) ->
  NY (y-f x) <= (M+D)*8^+j*(t x)^+j.
Proof.
move=> /andP[jp order] /andP[sp s1] dp mp ax tx limit fit.
apply: (@aer_glued_power R s sp j (M+D) _ _ jp (addr_ge0 mp dp) tx)=> n on.
have /andP[rp rs] := @aer_glued_radius_positive R s sp n.
have member : cell n x x.
  by split=> //; rewrite /= subrr inner_norm0 divr_gt0.
have err := aer_glued_jet_value (limit _ on) member.
have small : 0 <= r n <= 1 by apply/andP; split; [exact (ltW rp)|exact (le_trans rs s1)].
have bd := ler_wpM2l dp (aer_glued_power_order small order).
have tri := real_seminorm_triangle gy.1 (y-F n x x) (F n x x-f x).
rewrite addrA subrK (real_seminorm_subtract gy.1 (F n x x)) in tri.
rewrite mulrDl; exact (le_trans tri (lerD (fit _ on) (le_trans err bd))).
Qed.
End GluedValue.
