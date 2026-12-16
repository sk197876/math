(** OpenAI (2026), Proposition 7.3. The quantitative comparison with every active scale *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedLimit.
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
Local Notation region n u := (A `&` [set z | N (z-u) < r n]).
Local Notation err n := (C*(r n)^+p).
Local Notation good := (@aer_glued_fit_centre R m s t).
Local Notation matches := (@aer_glued_overlap R m Y NY gy A s k p C t F).
Hypotheses (mp : (0 < m)%N) (oa : (forall u, A u -> norm_domain_interior N A u)) (small : 0 < s <= 1)
  (inside : forall x, A x -> N x <= s/4) (cp : 0 < C)
  (lip : forall y z, t y-t z <= N (y-z))
  (match0 : matches) (bp : 0 < B) (initial : forall w, N w <= s -> jet A (F 0%N w) k s B)
  (convex : is_inner_convex A) (complete : is_complete_metric_space (real_norm_metric_space gy))
  (pk : (k < p)%N).


(** Source for [aer_glued_limit]: blueprint ce:center and
    eq:ce:overlap. The successive partitions stabilise at points
    with positive tent. Where the tent vanishes we still have
    the sum of the derivative bounds for the whole tail. *)
Theorem aer_glued_limit :
  exists (f : E -> Y) (D : R), [ /\ 0 < D, norm_class GN gy A f k &
    forall n x, A x -> t x <= r n/4 ->
      jet (cell n x) (fun y => f y-F n x y) k (r n) (D*(r n)^+p) ].
Proof.
have [K [kp choose]] := @aer_glued_partition_exists R m k mp.
have radii n : 0 < r n <= 1.
  have /andP[rp rs] := aer_glued_radius_positive (andP small).1 n.
  by rewrite rp (le_trans rs (andP small).2).
have each n : exists z : (X -> {fset X}) * (X -> X -> R),
    @aer_glued_partition R m k (r n) K z.1 z.2.
  have [I0 [v part]] := choose _ (radii n).
  by exists (I0,v).
have [family law] := choice each.
pose Idx n := (family n).1.
pose v n := (family n).2.
have part n : @aer_glued_partition R m k (r n) K (Idx n) (v n) := law n.
pose factor D := 129^+m*(2^+k*(K*D)).
pose price := 2^+k*factor (factor C).
have [f [cf tail]] := @aer_glued_average_limit R m Y NY gy A s k p C K t F
  Idx v oa small inside cp kp lip part match0 B bp initial convex complete pk.
exists f,(2*price + factor C); split=> //.
- have tw : (0:R) < 2 by rewrite ltr0n.
  have many : (0:R) < 129 by rewrite ltr0n.
  have factor_pos D (dp : 0 < D) : 0 < factor D :=
    mulr_gt0 (exprn_gt0 m many) (mulr_gt0 (exprn_gt0 k tw) (mulr_gt0 kp dp)).
  exact (addr_gt0 (mulr_gt0 tw (mulr_gt0 (exprn_gt0 k tw)
    (factor_pos _ (factor_pos _ cp)))) (factor_pos _ cp)).
move=> n x ax tx.
have rp := (andP (radii n)).1.
have sp := (andP small).1.
have here : good n x.
  split; first by move: (@inside x ax); lra.
  by lra.
have close : N (x-x) <= r n/16 by rewrite subrr (real_seminorm_zero GN.1); lra.
have [hit sub ob] := @aer_glued_cell R m A s oa small n x ax.
have first := aer_glued_jet_restrict (tail n) sub ob.
have local0 := @aer_glued_average_difference R m Y NY gy A s k p C K t F Idx v
  oa small inside cp kp lip part match0 n n x x (or_introl erefl) ax here close tx.
have second := aer_glued_jet_negative local0.
have sum0 := aer_glued_jet_add first second.
rewrite mulrDl /factor !mulrA.
rewrite !mulrA in sum0.
apply: (aer_glued_jet_eq sum0)=> y hy.
have same := @aer_glued_partial_identity R m Y A s k K t F Idx v small lip part n x
  tx y hy.
by rewrite same opprB addrA subrK.
Qed.
End GluedLimit.
