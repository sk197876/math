(** OpenAI (2026), Proposition 4.3. Comparison along
    the vertical interval of a contact. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import InwardCalculus ContactPotential ContactRegularDerivative
  GaussianDifferentiation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section NearHitComparison.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).

(** Source for [aer_near_hit_ratio]: blueprint
    eq:ct:nearhit-surplus. Compare F divided by the square
    of the radius at the endpoints. *)
Lemma aer_near_hit_ratio (F : R -> R) (s v : R) :
  0 < s -> s <= v ->
  (forall t, s <= t <= v -> exists d, D F t d /\ t*d <= 2*F t) ->
  s^+2*F v <= v^+2*F s.
Proof.
move=> sp sv diff.
have pos := lt_le_trans sp sv.
have quot : F v/(v^+2) - F s/(s^+2) <= 0*(v-s).
  apply: (@aer_upper_slope R (fun t => F t/(t^+2)) s v 0 sv)=> t it.
  have tp := lt_le_trans sp (andP it).1.
  have [d [df le]] := diff t it.
  have dr := real_curve_derivative_product df (aer_inverse_power_derivative 2 tp).
  eexists; split; first exact dr.
  have eqn : d*(t^+2)^-1 + F t*(-2*(t^+2)^-1/t) =
      (t*d-2*F t)*(t^+2)^-1/t.
    by field; rewrite (gt_eqF tp).
  rewrite eqn ler_pdivrMr // mul0r.
  apply: mulr_le0_ge0; first by rewrite subr_le0.
  by rewrite invr_ge0 sqr_ge0.
rewrite mul0r subr_le0 ler_pdivrMr ?exprn_gt0 // in quot.
rewrite -[leRHS]mulrA [(s^+2)^-1 * _]mulrC [leRHS]mulrA ler_pdivlMr ?exprn_gt0 // in quot.
by rewrite mulrC [leRHS]mulrC.
Qed.

Variables (A Z W : R -> R) (s rho : R).
Local Notation G t := (A t - (Z t+W t)).
Local Notation F t := (Z t+W t+A rho).

(** Source for [aer_near_hit_comparison]: blueprint
    eq:ct:nearhit-bank and eq:ct:nearhit-surplus. Subtract
    the cumulative integral Z and a decreasing primitive W
    of the error. Then G increases. Thus A is bounded above
    by Z + W + A(rho), whose quotient by t squared decreases.
    This avoids a separate integral of the radial tilt. *)
Theorem aer_near_hit_comparison :
  0 < s -> s <= rho -> 0 <= A s -> Z s = 0 ->
  (forall t, s <= t <= rho -> 0 <= Z t /\ 0 <= W t) ->
  (forall t, s <= t <= rho -> exists a z w,
     [ /\ D A t a, D Z t z, D W t w, z+w <= a & t*(z+w) <= 2*A t ]) ->
  forall v, s <= v <= rho ->
    Z v - W s <= A v /\ s^+2*A v <= v^+2*(A rho + W s).
Proof.
move=> sp sr pos start sign deriv.
have inc x y (sx : s <= x) (xy : x <= y) (yr : y <= rho) :
    G x <= G y.
  rewrite -subr_ge0 -(mul0r (y-x)).
  apply: (@aer_lower_slope R (fun t => G t) x y 0 xy)=> t /andP[xt ty].
  have it : s <= t <= rho by apply/andP; split; lra.
  have [a [z [w [da dz dw le _]]]] := deriv t it.
  exists (a-(z+w)); split; last by rewrite subr_ge0.
  exact (has_real_curve_derivative_subtract da (aer_contact_derivative_add dz dw)).
have upper t (st : s <= t) (tr : t <= rho) : A t <= F t.
  have [zp wp] := sign rho (introT andP (conj sr (lexx _))).
  have := inc t rho st tr (lexx _); lra.
move=> v /andP[sv vr]; split.
- have [_ wp] := sign v (introT andP (conj sv vr)).
  have before := inc s v (lexx _) sv vr.
  by rewrite start in before; lra.
apply: (le_trans (ler_wpM2l (sqr_ge0 s) (upper v sv vr))).
rewrite [A rho+W s]addrC -[W s]add0r -start.
apply: (@aer_near_hit_ratio (fun t => F t) s v sp sv)=> t /andP[st tv].
have tr := le_trans tv vr.
have [a [z [w [da dz dw _ le]]]] := deriv t (introT andP (conj st tr)).
exists (z+w+0); split.
- exact (aer_contact_derivative_add (aer_contact_derivative_add dz dw)
    (@aer_contact_constant_derivative R (A rho) t)).
by rewrite addr0; apply: (le_trans le); exact (ler_wpM2l (ler0n R 2) (upper t st tr)).
Qed.
End NearHitComparison.
