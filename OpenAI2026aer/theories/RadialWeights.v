(** OpenAI (2026), Lemma 8.2 and Proposition 8.4, blueprint
    in:new-variables, in:frequency and in:finish. The argument t of
    each radial weight is the square of the base distance rho. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals ereal topology ring lra.
From Federer Require Import RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve
  FlatPolynomialPositiveDifferential RealExponentialUP RealExponentialSealed
  RealExponentialLaws MeasureUP MeasureIntegralUP SummableRealFunctionUP
  SummableRealArithmetic StieltjesDistributionFunction.
From OpenAI2026aer Require Import RadialKernel RadialDifferentiation.
From Federer Require Import FlatExponentialPowerBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialWeights.
Variable R : realType.
Local Notation L := (@RealExponential.logarithm R).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).

(** Source for [aer_phi]: blueprint in:new-variables,
    eq:in:variables. *)
Definition aer_phi (p : nat) (r t : R) :=
  aer_radial_kernel p (r^+2)^-1 t.

(** Source for [aer_psi]: blueprint in:new-variables,
    eq:in:variables. *)
Definition aer_psi (p : nat) (r t : R) :=
  2 * p%:R * aer_phi p.-1 r t.

(** Source for [aer_phi_bounds]: blueprint in:finish,
    eq:in:selectedenergy and eq:in:heightlower. *)
Lemma aer_phi_bounds (p : nat) (r t : R) :
  0 <= t -> 0 <= aer_phi p r t <= 1.
Proof.
move=> t0.
have lo : 0 <= Num.max 0 (1-t/r^+2) by rewrite le_max lexx.
have hi : Num.max 0 (1-t/r^+2) <= 1.
  rewrite ge_max ler01 /=; have := divr_ge0 t0 (sqr_ge0 r); lra.
by rewrite /aer_phi /aer_radial_kernel exprn_ge0 // exprn_ile1.
Qed.

(** Source for [aer_psi_bounds]: blueprint in:finish,
    eq:in:heightlower. *)
Lemma aer_psi_bounds (p : nat) (r t : R) :
  0 <= t -> 0 <= aer_psi p r t <= 2 * p%:R.
Proof.
move=> t0.
have /andP[lo hi] := aer_phi_bounds p.-1 r t0.
have c0 : 0 <= (2 * p%:R:R) by rewrite mulr_ge0 ?ler0n.
by rewrite /aer_psi (mulr_ge0 c0 lo) /= -[leRHS]mulr1 ler_wpM2l.
Qed.

(** Source for [aer_phi_outside]: blueprint in:frequency.
    The weight vanishes also on the boundary of the ball. *)
Lemma aer_phi_outside (p : nat) (r t : R) :
  (0 < p)%N -> 0 < r -> r^+2 <= t -> aer_phi p r t = 0.
Proof.
move=> p0 r0 high.
have le : 1-t/r^+2 <= 0 by rewrite subr_le0 ler_pdivlMr ?exprn_gt0 // mul1r.
by rewrite /aer_phi /aer_radial_kernel (max_l le) expr0n (negbTE (lt0n_neq0 p0)).
Qed.

(** Source for [aer_psi_outside]: blueprint in:frequency.
    The first derivative vanishes at the same boundary. *)
Lemma aer_psi_outside (p : nat) (r t : R) :
  (2 <= p)%N -> 0 < r -> r^+2 <= t -> aer_psi p r t = 0.
Proof.
move=> p2 r0 high.
rewrite /aer_psi (aer_phi_outside _ r0 high) ?mulr0 //.
by case: p p2=> [|[|p]].
Qed.

(** Source for [aer_phi_inner]: blueprint in:finish,
    eq:in:selectedenergy. On the ball of radius 3r/4 the base of
    the power is at least 7/16. *)
Lemma aer_phi_inner (p : nat) (r t : R) :
  0 < r -> t <= (3*r/4)^+2 -> (7/16)^+p <= aer_phi p r t.
Proof.
move=> r0 small.
have lo : 7/16 <= 1-t/r^+2.
  have step : t/r^+2 <= 9/16.
    by rewrite ler_pdivrMr ?exprn_gt0 //; rewrite !expr2 in small *; nra.
  lra.
have first : 0 <= (7/16:R) by rewrite divr_ge0 ?ler0n.
have high : 7/16 <= Num.max 0 (1-t/r^+2) by rewrite le_max lo orbT.
exact: (lerXn2r p first (le_trans first high) high).
Qed.

(** Source for [aer_exponential_radius_power]: blueprint in:new-variables.
    Conversion of the normalisation to powers of the radius. *)
Lemma aer_exponential_radius_power (m : nat) (r : R) :
  0 < r -> E (m%:R*(-L r)) = (r^+m)^-1.
Proof.
move=> r0; by rewrite mulrN real_exponential_negative_inverse
  real_exponential_natural_multiple (real_exponential_logarithm laws).
Qed.

(** Source for [aer_normalised_moment_radius]: blueprint in:new-variables,
    eq:in:variables. *)
Lemma aer_normalised_moment_radius (m : nat) (I : R -> R) (r : R) :
  0 < r -> aer_normalised_moment m%:R I (-L r) = (r^+m)^-1*I ((r^+2)^-1).
Proof.
by move=> r0; rewrite /aer_normalised_moment
  (aer_exponential_radius_power m r0) (aer_exponential_radius_power 2 r0).
Qed.

(** Source for [aer_normalised_mass_radius]: blueprint in:new-variables,
    eq:in:variables. We keep the subtraction of two in R, including
    for curves. *)
Lemma aer_normalised_mass_radius (m : nat) (I : R -> R) (r : R) :
  0 < r -> aer_normalised_moment (m%:R-2) I (-L r) =
    r^+2*((r^+m)^-1*I ((r^+2)^-1)).
Proof.
move=> r0.
rewrite /aer_normalised_moment mulrBl (real_exponential_add laws)
  real_exponential_negative_inverse (aer_exponential_radius_power m r0)
  (aer_exponential_radius_power 2 r0) invrK; ring.
Qed.
End RadialWeights.
