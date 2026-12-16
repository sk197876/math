(** OpenAI (2026), Lemma 5.2. The horizontal comparison with radial remainder. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import ContactRegularDerivative
  ExcessComparison ExcessPayment.
From Federer Require Import ScalarAbsoluteValueCurve.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessBank.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

Variables (a b C : R) (A Z dA f D Y H J : R -> R).
Local Notation path := (fun t => a <= t <= b).

(** Source for [aer_excess_balance]: blueprint eq:ex:bank.
    D is the tilt, Y the reference cost, H the radial
    defect and J the reserved part of the background.
    Each contains the squared radius. *)
Record aer_excess_balance : Prop := {
  aer_excess_balance_cost : 1 <= C;
  aer_excess_balance_first : forall t, path t -> diff A t (dA t);
  aer_excess_balance_second : forall t, path t -> diff Z t (f t);
  aer_excess_balance_start : Z a = 0 /\ 0 <= f a;
  aer_excess_balance_terms : forall t, path t ->
    [ /\ 0 <= Z t, 0 <= D t, 0 <= Y t, 0 <= H t & 0 <= J t ];
  aer_excess_balance_source : forall t, path t -> f t = 2*A t-D t-C*Y t-J t;
  aer_excess_balance_error : forall t, path t ->
    `|dA t-(2*A t-D t+H t)| <= J t
}.

Hypothesis bank : aer_excess_balance.

(** Source for [aer_excess_balance_slope]: blueprint eq:ex:bank.
    The whole radial defect remains available in the
    difference of the two derivatives. *)
Lemma aer_excess_balance_slope t :
    path t -> [ /\ f t+C*Y t+H t <= dA t, f t <= dA t &
      2*A t-D t-J t <= dA t ].
Proof.
move=> it.
have [_ _ yn hn _] := aer_excess_balance_terms bank it.
have cost := mulr_ge0 (le_trans ler01 (aer_excess_balance_cost bank)) yn.
have eqn := aer_excess_balance_source bank it.
have le := aer_excess_balance_error bank it.
rewrite ler_norml in le; have [low high] := andP le.
by split; lra.
Qed.

(** Source for [aer_excess_balance_order]: blueprint eq:ex:bank. *)
Theorem aer_excess_balance_order t : path t -> 0 <= Z t <= A t.
Proof.
move=> it; have [at0 tb] := andP it.
have ia := introT andP (conj (lexx a) (le_trans at0 tb)).
have [start pos] := aer_excess_balance_start bank.
have [_ dn yn _ jn] := aer_excess_balance_terms bank ia.
have cost := mulr_ge0 (le_trans ler01 (aer_excess_balance_cost bank)) yn.
have eqn := aer_excess_balance_source bank ia.
have first : Z a <= A a by lra.
have full u (iu : a <= u <= t) : path u :=
  introT andP (conj (andP iu).1 (le_trans (andP iu).2 tb)).
apply/andP; split; first by have [zn _ _ _ _] := aer_excess_balance_terms bank it.
apply: (@aer_excess_bank R a t A Z dA f at0 first
  (fun u iu => aer_excess_balance_first bank (full u iu))
  (fun u iu => aer_excess_balance_second bank (full u iu)))=> u /andP[au ut].
by have [_ le _] := aer_excess_balance_slope (full u (introT andP (conj au (ltW ut)))).
Qed.

(** Source for [aer_excess_balance_gap]: blueprint eq:ex:bank.
    This gives the integrated radial estimate without
    choosing an antiderivative of the radial term. *)
Theorem aer_excess_balance_gap u v p :
    path u -> path v -> u <= v ->
    (forall t, u <= t < v -> p <= H t) ->
    Z v-Z u + p*(v-u) <= A v-A u.
Proof.
move=> iu iv uv low.
have full t (it : u <= t <= v) : path t :=
  introT andP (conj (le_trans (andP iu).1 (andP it).1)
    (le_trans (andP it).2 (andP iv).2)).
pose F := fun t => Z t+p*t-A t.
have der t (it : u <= t <= v) : diff F t (f t+p-dA t) :=
  has_real_curve_derivative_subtract
    (aer_contact_derivative_add (aer_excess_balance_second bank (full _ it))
      (scalar_slope_actual_derivative p t))
    (aer_excess_balance_first bank (full _ it)).
have le : F v <= F u.
  apply: (@aer_excess_nonincrease R u v (F : line -> line) uv
    (fun t it => real_derivative_continuous_at (der _ it)))=> t it.
  have it0 := introT andP (conj (andP it).1 (ltW (andP it).2)).
  exists (f t+p-dA t); split; last exact (der t it0).
  have [sl _ _] := aer_excess_balance_slope (full _ it0).
  have [_ _ yn _ _] := aer_excess_balance_terms bank (full _ it0).
  have cost := mulr_ge0 (le_trans ler01 (aer_excess_balance_cost bank)) yn.
  by have := low t it; lra.
rewrite /F in le; rewrite mulrBr; lra.
Qed.
End ExcessBank.
