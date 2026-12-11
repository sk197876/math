(** Federer (1969), 4.1.5, p. 350,
    used by 4.1.31, p. 390:
    exact small-ball masses and actual
    subset integrals transfer a genuine
    quotient limit along an original source
    inclusion. No inverse map is chosen
    outside the smaller open domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import ExtendedRealOrderTopology PartialFunctionUP
  MetricClosedBalls MeasureSubsetIntegral BallIntegralQuotientLimitUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [ball_integral_quotient_image_locality]:
    the local inclusion form of the
    exact quotient in 4.1.5, p. 350,
    as used for original normalized
    orientation in 4.1.31, p. 390. *)
Theorem ball_integral_quotient_image_locality
    (R : realType) (X Y : metricType R)
    (mu : set X->\bar R) (nu : set Y->\bar R) (inc : X->Y)
    (f : partial_function X (extended_real_line R))
    (g : partial_function Y (extended_real_line R)) (x : X) (l cap : R) :
  0<cap ->
  (forall r,0<r->r<cap->nu (metric_closed_ball (inc x) r)=mu (metric_closed_ball x r)) ->
  (forall r,0<r->r<cap->forall J : R,
    is_measure_subset_integral mu (metric_closed_ball x r) f J%:E ->
    is_measure_subset_integral nu (metric_closed_ball (inc x) r) g J%:E) ->
  is_ball_integral_quotient_limit mu f x l ->
  is_ball_integral_quotient_limit nu g (inc x) l.
Proof.
move=> hCap hMass hIntegral hLimit epsilon hEpsilon.
have [d [hD hClose]] := hLimit epsilon hEpsilon.
exists (Num.min cap d); split; first by rewrite lt_min hCap hD.
move=> r hR hSmall.
have /andP [hRCap hRD] : (r<cap)&&(r<d) by move: hSmall; rewrite lt_min.
have [J [mass [hMassValue [hPositive [hJ hError]]]]] := hClose r hR hRD.
exists J,mass; split; first by rewrite (hMass r hR hRCap).
split; first exact hPositive.
split; last exact hError.
exact: hIntegral r hR hRCap J hJ.
Qed.
