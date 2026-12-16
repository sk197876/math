(** OpenAI (2026), Proposition 8.4.
    Ambient balls over the inner base ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  realfun normedtype ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerCauchy InnerMetric InnerNormedTopology
  Hom RealNormUP NormDifferentialUP NormClassOneUP NormRegularity RealMetricBackground
  MetricClosedBalls HilbertFormCompactness MetricSubsetBackground InnerProductLaws
  CompactRelativeMaximum InnerClosedBallConvex NormDifferentialConvexBound
  EuclideanClosedBallCompact InnerNormTopologyAdapters.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import NearestTube BaseDistance RadialField HeightSize BundleCut.
From OpenAI2026aer Require Import BaseIncrement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InnerAmbientBall.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Variables (U S W : set X) (k : R) (s rho : X -> R) (u : X -> E).
Local Notation P := (@federer1959_nearest_point R n (closure S)).
Hypotheses (tube : @aer_nearest_tube R n m S U k)
  (dist : @aer_base_distance R n U m S W s rho u).
Variable F : E -> Hom E E.
Hypothesis dp : is_norm_class_one_field N N U P F.
Local Notation t := (fun x : X => s (P x)).
Local Notation R0 := (fun x : X => rho (P x)).
Local Notation v := (fun x : X => F x (u (P x))).
Local Notation ball := (@metric_closed_ball R X).
Local Notation z := (fun x : X => N (x-P x)).
Local Notation disk r := [set x : X | t x < r^+2].
Local Notation frac := (1/16:R).

(** Source for [aer_inner_margin]: blueprint in:finish,
    after eq:in:heightlower. The distance function need not be
    differentiable at the origin. *)
Lemma aer_inner_margin (a : X) (r : R) :
  0 < r -> disk ((1/4)*r) a -> ball a (frac*r) `<=` U ->
  ball a (frac*r) `<=` disk (3*r/4).
Proof.
move=> rp ha sub.
have tp : 0 < frac by rewrite divr_gt0.
have aa : ball a (frac*r) a.
  by rewrite /metric_closed_ball /= mdistxx ltW ?mulr_gt0.
have sq := (aer_base_radius tube dist dp).1.
have ar : R0 a < 1/4*r.
  have le : t a < (1/4*r)^+2 := ha.
  rewrite (sq a (sub a aa)) in le.
  rewrite ltNge; apply/negP=> rev.
  have pos : 0 < 1/4*r by rewrite mulr_gt0 ?divr_gt0.
  by move: le; rewrite ltNge (lerXn2r 2 (ltW pos) (le_trans (ltW pos) rev) rev).
move=> x bx.
have near := aer_base_increment tube dist dp (ltW (mulr_gt0 tp rp)) sub bx.
have le : R0 x < 3*r/4 by lra.
have [r0 _ _ _ _] := aer_height_size tube dist dp (sub x bx).
by rewrite /= (sq x (sub x bx)) (ltrXn2r 2 r0 le).
Qed.

Variables (b : X) (A D : R) (Y : set X).
Hypotheses (ub : U b) (ap : 0 <= A) (dp0 : 0 <= D)
  (base_bound : forall x, U x -> N (P x-b) <= A*R0 x)
  (height : forall x, U x -> Y x -> t x < 1 -> z x <= D*R0 x).

(** Source for [aer_inner_ambient_ball]: blueprint in:finish,
    after eq:in:heightlower. Choose one interval of radii on which
    every point above the inner ball has room for the mean value
    test. *)
Theorem aer_inner_ambient_ball :
  exists d0, 0 < d0 /\ forall r, 0 < r <= d0 ->
    forall a, U a -> Y a -> disk ((1/4)*r) a ->
      ball a (frac*r) `<=` U /\ ball a (frac*r) `<=` disk (3*r/4).
Proof.
have [e ep near] := (metricType_numDomainType.nbhs_mdistP b U).1
  (open_nbhs_nbhs (conj (aer_tube_open tube) ub)).
have {}ep : (0:R) < e by [].
have large : 0 < A+D+1 by rewrite ltr_wpDl ?addr_ge0.
exists (Num.min 1 (e/2/(A+D+1))); split; first by rewrite lt_min ltr01 /= !divr_gt0.
move=> r; rewrite le_min=> /andP[rp /andP[r1 small]] a ua ya ar.
have sq := (aer_base_radius tube dist dp).1.
have lt : t a < (1/4*r)^+2 := ar.
have rp4 : 0 < 1/4*r by rewrite mulr_gt0 ?divr_gt0.
have rr : 1/4*r <= r by lra.
have ra : R0 a <= r.
  rewrite leNgt; apply/negP=> rev.
  rewrite (sq a ua) ltNge (lerXn2r 2 (ltW rp4)
    (ltW (lt_trans rp rev)) (le_trans rr (ltW rev))) in lt.
  by [].
have at1 : t a < 1.
  exact (lt_le_trans lt (exprn_ile1 2 (ltW rp4) (le_trans rr r1))).
have ba : mdist b a <= (A+D)*r.
  apply: (le_trans (metric_triangle b (P a) a)).
  rewrite !inner_metric_distanceE -[b-_]opprB -[P a-a]opprB !inner_normN mulrDl.
  exact (lerD (le_trans (base_bound ua) (ler_wpM2l ap ra))
    (le_trans (height ua ya at1) (ler_wpM2l dp0 ra))).
have sub : ball a (frac*r) `<=` U.
  move=> x bx; apply: near; apply: (le_lt_trans (metric_triangle b a x)).
  apply: (le_lt_trans (lerD ba bx)).
  move: small; rewrite ler_pdivlMr // mulrC mulrDl mul1r; lra.
exact (conj sub (aer_inner_margin rp ar sub)).
Qed.

End InnerAmbientBall.
