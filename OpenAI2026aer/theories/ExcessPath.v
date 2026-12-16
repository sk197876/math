(** OpenAI (2026), Lemmas 5.2 and 5.5.
    The path and a traversal without mergers. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessPath.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

Variables (multi : bool) (P : nat).
Variables (t0 tb te a0 B K C C0 c0 Q0 : R).
Variables (a I A Z dA dZ D Y H : R -> R).
Local Notation path t := (t0 <= t <= te).
Local Notation band t := (tb <= t <= te).
Local Notation err t := (((a t)^+P)^-1 * I t).
Local Notation price t := (((L (a t))^+2)/(a t)).

(** Source for [aer_excess_path]: blueprint ex:new-path,
    ex:envelope, ex:bands and pk:witnesses. The time t is
    the logarithm of the radius s. The three functions D,
    Y and H are s squared times the Gaussian averages of
    the tilt, reference charge and transition tilt. On a
    reset the mass A supports I from below. At every other
    point the envelope is exponential on a neighbourhood. *)
Record aer_excess_path : Prop := {
  aer_excess_times : t0 <= tb < te;
  aer_excess_levels : a tb = B /\ a te = 2*B;
  aer_excess_traversal : forall t, band t -> B <= a t <= 2*B;
  aer_excess_floor : forall t, path t -> a0/2 <= a t;
  aer_excess_order : forall t, path t -> 0 <= Z t <= A t /\ A t <= I t;
  aer_excess_identity : forall t, path t -> I t = E (2*t-a t);
  aer_excess_level_continuous : forall t, path t ->
    {for t, continuous (a : line -> line)};
  aer_excess_value_continuous : forall t, path t ->
    {for t, continuous (I : line -> line)};
  aer_excess_first : forall t, path t -> diff A t (dA t);
  aer_excess_second : forall t, path t -> diff Z t (dZ t);
  aer_excess_margin : forall t, path t -> dZ t <= dA t;
  aer_excess_movement : forall t u, path t -> path u ->
    `|a t-a u| <= C* `|t-u|;
  aer_excess_ratio : forall t u, path t -> path u ->
    `|dZ t/I t-dZ u/I u| <= C* `|t-u|;
  aer_excess_free : forall t, path t -> I t != A t ->
    exists r : R, 0 < r /\ forall u, path u -> `|u-t| < r ->
      I u = E (K*(u-t))*I t;
  aer_excess_history : forall u t, path u -> path t -> u <= t ->
    I u <= I t \/ exists v, u <= v <= t /\ I u <= A v;
  aer_excess_components : forall t, band t -> [/\ 0 <= D t, 0 <= Y t & 0 <= H t];
  aer_excess_source : forall t, band t -> dZ t <= 2*A t-D t-Q0*Y t;
  aer_excess_horizontal : forall t, band t -> 2*A t-D t-I t/4 <= dA t;
  aer_excess_scalar : forall t, band t -> A t <= C0*(D t+Y t)+err t;
  aer_excess_initial : multi -> Z t0 <= (a0^+P)^-1 * I t0;
  aer_excess_previous : multi -> forall t, path t -> dZ t <= err t;
  aer_excess_transition : multi -> forall t, band t ->
    dZ t+c0* price t*H t <= err t
}.
End ExcessPath.
