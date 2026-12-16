(** OpenAI (2026), Lemmas 2.9 and 2.10. Differentiation
    of the Gaussian integral with respect to the scale. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExponentialRemainder.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).

(** Source for [aer_exponential_tangent]: blueprint eq:lt:gaussian-curved.
    Move the tangent inequality to the first of two given points. *)
Lemma aer_exponential_tangent (x y : R) :
  (y-x)*E x <= E y - E x.
Proof.
have pos := ltW (real_exponential_positive laws x).
have le := ler_wpM2r pos (real_exponential_tangent laws (y-x)).
rewrite mulrDl mul1r -(real_exponential_add laws) subrK in le.
by rewrite lerBrDl.
Qed.

(** Source for [aer_exponential_remainder]: blueprint
    eq:lt:gaussian-curved and eq:lt:height-gaussian. The tangent
    inequalities at both endpoints bound the quadratic error. *)
Theorem aer_exponential_remainder (x y u : R) :
  x <= u -> y <= u ->
  0 <= E y-E x-(y-x)*E x <= (y-x)^+2 * E u.
Proof.
move=> xu yu.
have low := aer_exponential_tangent x y.
have hi := aer_exponential_tangent y x.
rewrite -[x-y]opprB mulNr lerNl opprB in hi.
apply/andP; split; first by rewrite subr_ge0.
apply: (le_trans (lerB hi (lexx _))).
rewrite -mulrBr.
case: (leP 0 (y-x))=> sign0.
- apply: (le_trans (ler_wpM2l sign0 hi)).
  rewrite mulrA -expr2; apply: (ler_wpM2l (sqr_ge0 _)).
  by rewrite real_exponential_order.
apply: (le_trans (ler_wnM2l (ltW sign0) low)).
rewrite mulrA -expr2; apply: (ler_wpM2l (sqr_ge0 _)).
by rewrite real_exponential_order.
Qed.
(** Source for [aer_exponential_moment]: blueprint
    eq:lt:gaussian-curved and eq:lt:chart-tail. A polynomial
    times the exponential is bounded on the nonnegative axis. *)
Lemma aer_exponential_moment (n : nat) (u t : R) :
  (0 < n)%N -> 0 < u -> 0 <= t ->
  t^+n * E (-(u*t)) <= (n%:R/u)^+n.
Proof.
move=> pn up tn.
case: (eqVneq t 0)=> [->|ne].
- rewrite expr0n (negbTE (lt0n_neq0 pn)) /= mul0r.
  by rewrite exprn_ge0 ?divr_ge0 ?ler0n // ltW.
have tp : 0 < t by rewrite lt_neqAle eq_sym ne tn.
have bound := real_exponential_negative_power_upper pn (mulr_gt0 up tp).
apply: (le_trans (ler_wpM2l (exprn_ge0 n tn) bound)).
rewrite -exprMn.
have eq : t*(n%:R/(u*t)) = n%:R/u by field; rewrite !gt_eqF.
by rewrite eq.
Qed.

(** Source for [aer_laplace_remainder]: blueprint
    eq:lt:gaussian-curved. The quadratic bound is independent
    of the squared distance t, for either sign of z. *)
Theorem aer_laplace_remainder (u z t : R) :
  0 < u -> `|z| < u/2 -> 0 <= t ->
  0 <= E (-((u+z)*t))-E (-(u*t))+z*(t*E (-(u*t))) <= (4/u)^+2 * z^+2.
Proof.
move=> up small tn.
have hp := divr_gt0 up (ltr0n R 2).
have uu : u/2 <= u by rewrite ler_pdivrMr //; apply: ler_peMr (ltW up) _; rewrite ler1n.
have uz : u/2 <= u+z by move: small; rewrite ltr_norml=> /andP[lo _]; lra.
have x0 : -(u*t) <= -(u/2*t) by rewrite lerN2; exact (ler_wpM2r tn uu).
have y0 : -((u+z)*t) <= -(u/2*t) by rewrite lerN2; exact (ler_wpM2r tn uz).
have hi := aer_exponential_remainder x0 y0.
have eq : -((u+z)*t) - -(u*t) = -(z*t) by ring.
rewrite eq mulNr opprK -(mulrA z t) sqrrN exprMn in hi.
apply/andP; split; first exact (andP hi).1.
apply: (le_trans (andP hi).2).
have le := aer_exponential_moment (ltac:(by []) : (0 < 2)%N) hp tn.
have inv : 2/(u/2) = 4/u by field; rewrite gt_eqF.
rewrite inv in le.
by rewrite -(mulrA (z^+2) (t^+2)) [z^+2*_]mulrC; exact (ler_wpM2r (sqr_ge0 z) le).
Qed.
End ExponentialRemainder.
