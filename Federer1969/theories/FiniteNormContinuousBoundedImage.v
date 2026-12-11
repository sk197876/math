(** Federer (1969), 4.1.31, p. 391:
    the original bounded open set
    stays bounded under the global
    class-one coordinate change. Reuse finite
    dimensional compact norm balls and
    the existing compact continuity bound.
    The target normed space needs
    no separability or completeness hypothesis. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormClassOneUP LinearBasis
  FiniteNormBoundedCompact NormCompactFunctionBound MetricClosedBalls
  CoveringFamilyUP CoveringFamilyLaws MetricBoundedUnion MetricBoundedClosureLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [finite_norm_continuous_bounded_image]:
    the finite-dimensional source bound needed
    after the original coordinate change
    of 4.1.31, p. 391.
    The given set may be
    empty; all compactness and target
    norm bounds are derived internally. *)
Theorem finite_norm_continuous_bounded_image
    (R : realType) (X Y : lmodType R) NX NY
    (hNX : is_real_norm NX) (hNY : is_real_norm NY)
    d (e : 'I_d->X) (he : is_basis e) (A : set X) (f : X->Y) :
  @metric_set_bounded R (real_norm_metric_space hNX) A ->
  norm_class_zero NX NY (fun _=>True) f ->
  @metric_set_bounded R (real_norm_metric_space hNY) (f @` A).
Proof.
move=> hBound hClass.
pose XT := real_norm_metric_space hNX.
pose YT := real_norm_metric_space hNY.
have [r [hr hBall]] := @metric_bounded_distance_bound R XT A 0 hBound.
pose K := @metric_closed_ball R XT 0 r.
have hCompact : @compact XT K.
  exact: (@finite_norm_metric_boundedly_compact R X NX hNX d e he 0 r hr).
have [M [hM hCap]] := @norm_class_zero_compact_bounded R X Y NX NY hNX hNY
  (fun _=>True) K f hCompact (fun _ _=>Logic.I) hClass.
have hImage : f @` A `<=` @metric_closed_ball R YT 0 M.
  move=> y [x hx <-].
  change (is_true (NY (0-f x)<=M)).
  rewrite sub0r (real_seminorm_negate hNY.1).
  exact: hCap x (hBall x hx).
exact: (@metric_bounded_subset R YT (f @` A) (@metric_closed_ball R YT 0 M)
  hImage (@covering_closed_ball_bounded R YT 0 M (ltW hM))).
Qed.
