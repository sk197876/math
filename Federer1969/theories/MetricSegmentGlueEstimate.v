(** Federer (1969), 4.1.29, p. 387: the cross-boundary estimate
    for the glued map which is the identity on D and the
    level retraction off D. This supporting inequality applies
    in every metric space when the chosen intermediate point
    splits the source distance exactly. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import LipschitzUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [metric_segment_glue_estimate]: the displayed
    estimate with coefficient sup{mu,1} in 4.1.29, p. 387.
    In the original application u belongs to the regular level,
    so the level retraction fixes u. The assumptions retain
    precisely the two distances appearing in that estimate. *)
Lemma metric_segment_glue_estimate (R : realType) (X : metricType R)
    (f : X -> X) (a u b : X) (mu : R) :
  mdist (f a) u <= mu * mdist a u ->
  mdist a u + mdist u b = mdist a b ->
  mdist (f a) b <= Order.max mu 1 * mdist a b.
Proof.
move=> hBound hSplit.
have hMu : mu <= Order.max mu 1 by rewrite le_max lexx.
have hOne : 1 <= Order.max mu 1 by rewrite le_max lexx orbT.
apply: le_trans (metric_triangle (f a) u b) _.
apply: le_trans (lerD hBound (lexx (mdist u b))) _.
have hLeft := ler_wpM2r (mdist_ge0 a u) hMu.
have hRight := ler_wpM2r (mdist_ge0 u b) hOne.
have hSum := lerD hLeft hRight.
by rewrite mul1r -mulrDr hSplit in hSum.
Qed.
