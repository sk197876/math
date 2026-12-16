(** Kolasiński, Lemma 10.7. The derivative estimate in 9.12 gives
    the Lipschitz bound for the uncut comparison on the base of
    the nearest-point region of 9.13. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomOperator
  FiniteCoordinates InnerNorm InnerMetric InnerConvex InnerClosedBallConvex
  RealNormUP HilbertFormCompactness Hom HomSpaceTopology NormDifferentialUP NormRegularity
  NormDifferentialConvexBound CurrentMapDifferential CoveringFamilyUP MetricClosedBalls.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonRawSlope.
Variables (R : realType) (m l : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation JP := (@euclidean_inner_productP R l).
Local Notation NX := (inner_norm IP).
Local Notation NY := (inner_norm JP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GY := (inner_norm_real_norm JP).
Local Notation T := ([the metricType R of inner_metric_space IP]).
Local Notation K s := (@metric_closed_ball R T 0 s).
Variables (s L : R) (u : X -> Y).
Local Notation U := ([set x : T | NX (x-0) < 32*s]).
Local Notation D := (@current_map_differential R m l U u).

Theorem mk2_10_7_comparison_raw_slope :
  0 < s -> 0 <= L -> norm_class_all_orders GX GY U u ->
  (forall x, K (4*s) x -> @euclidean_operator_norm R m l (D x) <= L) ->
  forall x y, NX x < 3*s/2 -> NX y < 3*s/2 -> NY (u x-u y) <= L*NX (x-y).
Proof.
move=> s0 L0 smooth cap.
pose S := K (3*s/2).
have rd : 3*s/2 <= 4*s.
  rewrite ler_pdivrMr ?ltr0n //.
  have e : (4:R)*s*2=8*s by ring.
  by rewrite e ler_pM2r ?ler_nat.
have rU : 3*s/2 < 32*s.
  have more : 4*s < 32*s by rewrite ltr_pM2r ?ltr_nat.
  exact: le_lt_trans rd more.
have in_dom x : S x -> U x.
  move=> near.
  change (is_true (mdist (0:T) x <= 3*s/2)) in near.
  rewrite inner_metric_distanceE sub0r inner_normN in near.
  by rewrite /mkset subr0; exact: le_lt_trans near rU.
have in_large x : S x -> K (4*s) x by move=> near; exact: le_trans near rd.
have point x : S x -> exists A : Hom X Y, has_norm_differential NX NY U u x A /\
    forall h, NY (A h) <= L*NX h.
  move=> near; exists (D x); split.
  - exact: (@current_map_differential_actual R m l U u smooth x (in_dom x near)).
  move=> h; apply: le_trans _ (@ler_wpM2r R (NX h) (inner_norm_nonnegative IP h) _ _ (cap x (in_large x near))).
  exact: (@hom_operator_norm_bound R X Y _ _ IP JP m (@coordinate_basis R m)
    (@coordinate_basisP R m) (D x) h).
have convex : is_inner_convex S := @inner_metric_closed_ball_convex R X _ IP 0 (3*s/2).
have slope := @norm_differential_convex_bound R X Y NX NY GX GY U S u L convex L0 point.
have inside x : NX x < 3*s/2 -> S x.
  by rewrite /S /metric_closed_ball /mkset inner_metric_distanceE sub0r inner_normN; exact: ltW.
move=> x y Xs Ys; exact: slope x y (inside x Xs) (inside y Ys).
Qed.

End DecayComparisonRawSlope.
