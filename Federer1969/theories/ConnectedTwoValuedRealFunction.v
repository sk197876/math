(** Federer (1969), 4.1.31, p. 389:
    connectedness makes the relative sign of
    two orienting fields constant. This
    supporting topology lemma reuses the
    earlier connected local-constancy theorem;
    it assumes no path or chart. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import RealMetricBackground ConnectedLocalConstancy.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [connected_two_valued_real_function]:
    the connectedness inference in 4.1.31,
    p. 389. A continuous scalar function
    with two separated possible values is
    locally constant, hence constant on
    the original connected space. Empty
    spaces are included. *)
Theorem connected_two_valued_real_function (R : realType)
    (X : topologicalType) (f : X -> real_line_metric R) (c d : R) :
  c != d -> continuous f ->
  (forall x, f x = c \/ f x = d) -> connected (@setT X) ->
  forall a b, f b = f a.
Proof.
move=> hDifferent hF hRange hConnected.
have hGap : 0 < `|c-d| by rewrite normr_gt0 subr_eq0.
have hLocal x : nbhs x [set z | setT z /\ f z = f x].
  pose W : set (real_line_metric R) :=
    [set y | mdist (f x) y < `|c-d|].
  have hW : nbhs (f x) W.
    apply: (proj2 (metricType_numDomainType.nbhs_mdistP (f x) W)).
    exists `|c-d| => // y hY; exact hY.
  have hPre : nbhs x (f @^-1` W) := @hF x W hW.
  apply: (filterS _ hPre) => z hNear; split; first exact Logic.I.
  change (is_true (@mdist R (real_line_metric R) (f x) (f z) < `|c-d|)) in hNear.
  case: (hRange x) => hX; case: (hRange z) => hZ.
  - by rewrite hX hZ.
  - exfalso; move: hNear.
    by rewrite real_line_metric_distanceE hX hZ ltxx.
  - exfalso; move: hNear.
    by rewrite real_line_metric_distanceE hX hZ distrC ltxx.
  - by rewrite hX hZ.
move=> a b.
exact: (@connected_local_constancy X (real_line_metric R) setT f
  hConnected (fun x _ => hLocal x) a b (Logic.I) (Logic.I)).
Qed.
