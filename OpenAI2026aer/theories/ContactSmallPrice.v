(** OpenAI (2026), proof of Proposition 4.3.
    A common parameter for the cells of a small node. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound.
From OpenAI2026aer Require Import SignedExcessRates SeparationBudget.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SmallPrice.
Variables (R : realType) (m : nat).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation F := (@aer_signed_rate R).
Variables (r D C delta b T u : R).
Let h := r/64.
Let d := E (-T).
Local Notation D0 := (D*64^+m).
Local Notation B := (u+d*r^+m).
Local Notation a := (@aer_group_budget R m d C h u).
Hypotheses (rp : 0 < r) (cn : 0 <= C) (dp : 0 < delta) (bp : 0 <= b)
  (bt : b/2 <= T) (high : C*D0 <= b) (low : D0/delta <= b)
  (un : 0 <= u) (size : u <= D*r^+m*E (-(2*b))).

Local Lemma radius_positive : 0 < h.
Proof. by rewrite /h; move: rp; lra. Qed.

Local Lemma scaled_energy : u <= D0*E (-(2*b))*h^+m.
Proof.
have eqn : 64*h = r by rewrite /h; field.
apply: (le_trans size); rewrite [D0*_ * _]mulrAC -[D0*_]mulrA -exprMn eqn.
exact (lexx _).
Qed.

Local Lemma absorb (x : R) : x <= b -> x*E (-(2*b)) <= E (-b/2).
Proof.
move=> high0.
have ub : x <= E b by have := real_exponential_tangent laws b; lra.
apply: (le_trans (ler_wpM2r (ltW (real_exponential_positive laws _)) ub)).
by rewrite -(real_exponential_add laws) real_exponential_order; move: bp; lra.
Qed.

(** Source for [aer_contact_small_density]: blueprint
    eq:ct:small-envelope. Use the energy of the whole node
    to test the smallness hypothesis on each enlarged cell. *)
Lemma aer_contact_small_density : u/h^+m <= delta.
Proof.
rewrite ler_pdivrMr ?exprn_gt0 ?radius_positive //.
apply: (le_trans scaled_energy); apply: ler_wpM2r; first exact (ltW (exprn_gt0 m radius_positive)).
rewrite -[delta in leRHS]mul1r -ler_pdivrMr // mulrAC.
apply: (le_trans (absorb low)).
by rewrite -[1 in leRHS](real_exponential_zero laws) real_exponential_order; move: bp; lra.
Qed.

(** Source for [aer_contact_small_parameter]: blueprint
    eq:ct:group-budget and eq:ct:child-parameter. Full node
    energy gives an upper bound common to both restrictions. *)
Theorem aer_contact_small_parameter :
    exists t, [ /\ b/2 <= t <= T, C*u <= E (-t)*h^+m &
      E (-t)*h^+m <= (1+C)*B ].
Proof.
have hp := radius_positive.
have ep := real_exponential_positive laws (-T).
have [p bound upper] := @aer_group_budget_bounds R m d C h u (ltW ep) cn hp un.
have small : C*u <= E (-b/2)*h^+m.
  apply: (le_trans (ler_wpM2l cn scaled_energy)); rewrite mulrA [C*(_ * _)]mulrA.
  exact (ler_wpM2r (ltW (exprn_gt0 m hp)) (absorb high)).
exists (-L a); split.
- exact (@aer_group_parameter_range R m C h u T b bt small hp).
- by rewrite opprK (real_exponential_logarithm laws (lt_le_trans ep p)).
rewrite opprK (real_exponential_logarithm laws (lt_le_trans ep p)).
apply: (le_trans upper).
have hr : h <= r by rewrite /h; move: rp; lra.
have le := ler_wpM2l (ltW ep) (lerXn2r m (ltW hp) (ltW rp) hr).
have pos := mulr_ge0 cn (mulr_ge0 (ltW ep) (ltW (exprn_gt0 m rp))).
rewrite mulrDl mul1r mulrDr.
by rewrite /d; move: un; lra.
Qed.

(** Source for [aer_contact_small_rate]: blueprint
    eq:ct:group-budget-sum. The normalised signed estimate
    tests half the original weight in shifted coordinates. *)
Theorem aer_contact_small_rate (q : nat) (t : R) :
    E (-F q t) <= E (-((L T)^+3)) ->
    E (-t)*h^+m <= (1+C)*B ->
    E (-F q t)*E (-t)*h^+m <= E (-((L T)^+3))*((1+C)*B).
Proof.
move=> rate price; rewrite -mulrA.
exact (ler_pM (ltW (real_exponential_positive laws _))
  (mulr_ge0 (ltW (real_exponential_positive laws _))
    (ltW (exprn_gt0 m radius_positive))) rate price).
Qed.
End SmallPrice.
