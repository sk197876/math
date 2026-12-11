(** Federer (1969), 5.2.8(3), p. 544, with 3.1.1. A common bound for
    all partial derivatives of a function on the whole of R^m bounds its
    increments by m times that bound times the Euclidean length. *)
From mathcomp Require Import all_boot all_order all_algebra reals lra.
From Federer Require Import RealNormUP GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerNorm NormPartialDerivative
  NormPartialDerivativeBallBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section PartialDerivativeCoordinateIncrement.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Variable W : lmodType R.
Variable NW : W -> R.
Hypothesis hNW : is_real_norm NW.

(** Source for [partial_derivative_coordinate_increment]: Federer
    5.2.8(3), p. 544, the estimate |g_eps(x+h) - g_eps(x)| <= m [...] |h|.
    If g has at every point a partial derivative in every coordinate
    direction, of norm at most L, then |g(x+h) - g(x)| <= m L |h|. The
    proof follows the coordinate path from x to x + h. *)
Theorem partial_derivative_coordinate_increment (g : X -> W) (L : R) :
  0 <= L ->
  (forall x i, exists v : W, has_norm_partial_derivative NW g x i v /\
    NW v <= L) ->
  forall x h, NW (g (x + h) - g x) <= m%:R * L * N h.
Proof.
move=> hL hDer x h.
have hr : N h < N h + 1 by rewrite ltrDl ltr01.
exact: (@norm_partial_derivative_ball_increment R m W NW hNW g x (N h + 1) L
  hL (fun y _ => hDer y) h hr).
Qed.

(** Source for [partial_derivative_field_coordinate_increment]: Federer
    5.2.8(3), p. 544, the same estimate with the partial derivatives
    given as functions q i, D_i g = q i, of norm at most L. *)
Theorem partial_derivative_field_coordinate_increment (g : X -> W)
    (q : 'I_m -> X -> W) (L : R) :
  0 <= L ->
  (forall x i, has_norm_partial_derivative NW g x i (q i x)) ->
  (forall x i, NW (q i x) <= L) ->
  forall x h, NW (g (x + h) - g x) <= m%:R * L * N h.
Proof.
move=> hL hDer hBound.
apply: (partial_derivative_coordinate_increment hL)=> x i.
by exists (q i x); split; [exact: hDer | exact: hBound].
Qed.

End PartialDerivativeCoordinateIncrement.
