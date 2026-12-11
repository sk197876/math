(** Federer (1969), 4.1.29, p. 387: a continuous separating
    function crosses its chosen level on the segment joining the two
    sides. On a convex neighbourhood the crossing point stays in that
    neighbourhood and splits the norm distance exactly. This uses only
    the original intermediate value theorem and the segment norm laws. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets set_interval reals topology normed_module normedtype.
From Federer Require Import RealNormUP NormMetric RealMetricBackground
  NormMetricScaleContinuity NormClosureLaws InnerConvex ConvexMetricSegment
  NormSegmentSplitDistance.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [norm_segment_level_crossing]: the point u in
    the displayed estimate of 4.1.29, p. 387. No strict convexity,
    positive segment length, compactness or regular-value premise is
    needed for this intermediate-value supporting assertion. *)
Theorem norm_segment_level_crossing (R : realType)
    (X : lmodType R) (N : X -> R) (hN : is_real_norm N)
    (S : set X) (psi : real_norm_metric_space hN -> R^o)
    (r : R) (a b : real_norm_metric_space hN) :
  is_inner_convex S -> continuous psi -> S a -> S b ->
  psi a < r -> r <= psi b ->
  exists u : real_norm_metric_space hN,
    S u /\ psi u = r /\ mdist a u + mdist u b = mdist a b.
Proof.
move=> hConvex hPsi ha hb hLow hHigh.
pose F := fun t : real_line_metric R => psi (metric_segment_point a b t).
have hF : continuous F.
  move=> t.
  have hOrbit := @real_norm_metric_scalar_orbit_continuous R X N hN (b-a) t.
  have hTranslate := @real_norm_metric_translate_continuous R X N hN
    a (t*:(b-a)).
  have hSegment := continuous_comp hOrbit hTranslate.
  exact: continuous_comp hSegment (hPsi (metric_segment_point a b t)).
have hLeft : F 0 = psi a by rewrite /F metric_segment_zero.
have hRight : F 1 = psi b by rewrite /F metric_segment_one.
have hOrder : F 0 <= F 1.
  rewrite hLeft hRight; exact: le_trans (ltW hLow) hHigh.
have hBounds : Num.min (F 0) (F 1) <= r <= Num.max (F 0) (F 1).
  by rewrite min_l // max_r // hLeft hRight (ltW hLow) hHigh.
have [t ht hValue] := @IVT R F 0 1 r ler01
  (continuous_subspaceT hF) hBounds.
have /andP [ht0 ht1] : 0 <= t <= 1.
  by move: ht; rewrite /= in_itv /=.
exists (metric_segment_point a b t); split.
- exact: (@metric_segment_in_convex R X S hConvex a b t ha hb ht0 ht1).
- split; first exact: hValue.
  exact: (@norm_segment_split_distance R X N hN a b t ht0 ht1).
Qed.
