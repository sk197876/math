(** OpenAI (2026), Section 5. Representation of the wells. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import ExcessMaximum.

From OpenAI2026aer Require Import ExcessCrossing ExcessPersistence ExcessFree.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessRepresentation.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).




Variable X : metricType R.
Variables (l r : R) (W : set X) (A : R -> set X) (D : line -> line).
Local Notation stage := (fun t => l <= t <= r).
Local Notation rep := (fun t w => exists x, A t x /\ mdist w x <= D t).
Hypotheses (lr : l <= r) (first : forall w, W w -> rep l w)
  (dp : forall t, stage t -> 0 < D t)
  (cd : forall t, stage t -> {for t, continuous D})
  (gap : forall t, stage t -> forall w z, W w -> W z ->
    mdist w z <= 4*D t -> w = z)
  (covered : forall t, stage t -> forall x, A t x ->
    exists w, W w /\ mdist w x <= D t)
  (overlap : forall t, stage t -> exists h, 0 < h /\
    forall u, stage u -> `|u-t| < h ->
    (forall x, A t x -> exists y, A u y /\ mdist x y <= D t) /\
    (forall y, A u y -> exists x, A t x /\ mdist y x <= D t)).

(** Source for [aer_excess_representation]: blueprint ex:barrier.
    At a nearby time each majority entry can be matched
    to one at the present time and conversely. This is
    enough to exclude the disappearance of a whole group. *)
Theorem aer_excess_representation :
    forall w, W w -> rep r w.
Proof.
move=> w ww.
apply: (@aer_excess_persistence R l r (fun t => rep t w) lr (@first w ww)).
move=> t it.
have [h [hp matches]] := @overlap _ it.
have pos := @dp _ it.
have [k [kp close]] := @aer_excess_near R D t (2*D t) (@cd _ it) (ltac:(by lra)).
exists (Num.min h k); split; first by rewrite lt_min hp kp.
move=> u iu; rewrite lt_min=> /andP[uh uk].
have [forward back] := matches u iu uh.
have small := close u uk.
split.
- move=> [y [ay wy]].
  have [x [ax yx]] := back y ay.
  have [z [wz zx]] := @covered t it x ax.
  have eqn : w = z.
    apply: (@gap _ it w z ww wz).
    have wyx := metric_triangle w y x.
    have wxz := metric_triangle w x z.
    by rewrite (metric_sym x z) in wxz; lra.
  by exists x; rewrite eqn.
move=> [x [ax wx]].
have [y [ay xy]] := forward x ax.
have [z [wz zy]] := @covered u iu y ay.
have eqn : w = z.
  apply: (@gap _ it w z ww wz).
  have wxy := metric_triangle w x y.
  have wyz := metric_triangle w y z.
  by rewrite (metric_sym y z) in wyz; lra.
by exists y; rewrite eqn.
Qed.
End ExcessRepresentation.
