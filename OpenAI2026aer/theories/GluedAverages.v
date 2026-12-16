(** OpenAI (2026), Proposition 7.3. Regularity of the partial graphs and their limit *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedAverages.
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
Variables (B : R).
Hypotheses (bp : 0 < B) (initial : forall w, N w <= s -> jet A (F 0%N w) k s B).
Local Notation change0 := (@aer_glued_update R m Y s t F Idx v).
Local Notation partial0 := (@aer_glued_partial R m Y s t F Idx v).
Local Notation price := (2^+k*(factor (factor C))).


(** Source for [aer_glued_double]: blueprint ce:center.
    Express the finer partition bound at the coarser radius. *)
Lemma aer_glued_double (D r0 : R) (u : E -> Y) :
  0 < r0 -> 0 <= D -> jet A u k (r0/2) D -> jet A u k r0 (2^+k*D).
Proof.
move=> rp dp [cu bd]; split=> // i ik x ax z dz.
have step := bd i ik x ax z dz.
have same : D/(r0/2)^+i = 2^+i*D/r0^+i
  by rewrite exprMn exprVn invfM invrK; ring.
rewrite same in step; apply: le_trans step _.
apply: ler_wpM2r; first by rewrite invr_ge0 exprn_ge0 ?ltW.
apply: ler_wpM2r; first exact dp.
rewrite -[k](subnK ik) exprD.
by apply: ler_peMl; rewrite ?exprn_ge0 ?exprn_ege1 ?ler1n.
Qed.

(** Source for [aer_glued_initial_average]: blueprint ce:center.
    Each initial fit is defined across the whole comparison
    domain. The first partition uses only centres inside the
    initial ball. *)
Lemma aer_glued_initial_average :
  jet A (average 0%N) k s (factor B).
Proof.
have first : r 0%N = s by rewrite /aer_scale_radius expr0 divr1.
have start := part 0%N; rewrite first in start.
apply: (@aer_glued_mix_bound R m Y NY gy (Idx 0%N) (v 0%N) k s K start A
  (F 0%N) B (andP small).1 kp (ltW bp)).
move=> x ax; exists A; split; first exact ax.
- exact (@subset_refl X _).
- exact oa.
move=> w mem.
have [_ near _ _] := start x.
have tri := inner_norm_triangle hA (w-x) x; rewrite subrK in tri.
apply: initial.
by move: (andP small).1 (@inside x ax) (near w mem); lra.
Qed.

(** Source for [aer_glued_increment]: blueprint ce:center,
    the small difference of fits at adjacent scales. *)
Lemma aer_glued_increment n :
  jet A (fun x => partial0 n.+1 x-partial0 n x) k (r n) (price*(r n)^+p).
Proof.
have same : (fun x => partial0 n.+1 x-partial0 n x) = change0 n.
  apply: funext=> x.
  change (partial0 n x + change0 n x-partial0 n x = change0 n x).
  by rewrite addrAC subrr add0r.
rewrite same.
have rp := (andP (aer_glued_radius_positive (andP small).1 n)).1.
have step := @aer_glued_update_bound R m Y NY gy A s k p C K t F Idx v
  oa small inside cp kp lip part match0 n.
rewrite aer_scale_radius_step in step.
rewrite -!mulrA.
apply: (aer_glued_double rp _).
- by rewrite !mulr_ge0 ?exprn_ge0 ?ltW.
exact step.
Qed.

(** Source for [aer_glued_partial_class]: blueprint ce:center.
    Every partial graph has the same finite order. *)
Lemma aer_glued_partial_class n : norm_class GN gy A (partial0 n) k.
Proof.
elim: n=> [|n ih]; first exact aer_glued_initial_average.1.
have step := @aer_glued_update_bound R m Y NY gy A s k p C K t F Idx v
  oa small inside cp kp lip part match0 n.
exact (norm_class_add ih step.1).
Qed.

(** Source for [aer_glued_average_limit]: blueprint ce:center.
    Uniform convergence of the derivative series gives the
    limiting graph and its local comparison with the partial
    graphs at the full derivative order. *)
Theorem aer_glued_average_limit :
  is_inner_convex A -> is_complete_metric_space (real_norm_metric_space gy) ->
  (k < p)%N ->
  exists f : E -> Y, norm_class GN gy A f k /\
    forall n, jet A (fun x => f x-partial0 n x) k (r n) (2*price*(r n)^+p).
Proof.
move=> convex complete pk.
have nn : 0 <= price by rewrite !mulr_ge0 ?exprn_ge0 ?ltW.
exact (@aer_glued_series R E Y N NY GN gy A k partial0 s price p convex complete
  (andP small).1 nn pk aer_glued_partial_class aer_glued_increment).
Qed.
End GluedAverages.
