(** OpenAI (2026), Section 5. The comparison from one well. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From Federer Require Import ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import RadialDifferentiation InwardBarrier ExcessSupport
  ContactPotential GaussianDifferentiation ExcessComparison ExcessSlope
  ExcessBank.

From OpenAI2026aer Require Import ExcessBarrier ExcessInitialPrice ExcessInitialGap
  ExcessInitialComparison.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessInitialStart.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).
Variables (a b C : R) (A Z dA f D Y H J : R -> R).
Local Notation path := (fun t => a <= t <= b).
Hypothesis bank : @aer_excess_balance R a b C A Z dA f D Y H J.


Variables (x L0 C0 M I U level p : R).
Local Notation h := ((8*L0)^-1).
Local Notation d := ((8*C0)^-1).
Local Notation w := (d/(8*M)).
Local Notation price := (2*L0*I).
Local Notation fee := (w*d*I).
Local Notation past := (fun t => a <= t <= x).
Hypotheses (l1 : 1 <= L0) (c1 : 1 <= C0) (m1 : 1 <= M)
  (ip : 0 < I) (ix : path x)
  (level0 : 1 <= level) (big : 1+@aer_excess_initial_allowance R C0 M L0 <= p)
  (high : A x <= I) (moment : U <= M*I)
  (source : forall t, past t -> f t <= price)
  (earlier : forall t, past t -> x-h <= t -> I/4 <= A t ->
    A t <= C0*(D t+Y t)+I/8 /\
    exists V error, [ /\ V <= M*I, error <= d*I/2 &
      4*w*D t <= H t+4*w^+2*V+2*w*error ]).

(** Source for [aer_excess_initial_start]: blueprint ex:initialization.
    Apply the radial square on a short preceding interval
    only if the Gaussian mass there is large. *)
Theorem aer_excess_initial_start :
    0 <= @aer_excess_barrier R false p level I (Z x) U.
Proof.
have [length small low _] := @aer_excess_initial_payment R C0 M L0 I c1 m1 l1 (ltW ip).
have pn := mulr_ge0 (mulr_ge0 (ler0n R 2) (le_trans ler01 l1)) (ltW ip).
have pay t (it : past t) (near0 : x-h <= t) (mass : I/4 <= A t) : fee <= H t+C*Y t.
  have bt : path t := introT andP
    (conj (andP it).1 (le_trans (andP it).2 (andP ix).2)).
  have [_ _ yn _ _] := aer_excess_balance_terms bank bt.
  have [scalar [V [error [cap bound radial]]]] := @earlier t it near0 mass.
  exact (@aer_excess_initial_price R C0 M c1 m1 C I (A t) V (D t) (Y t)
    (H t) error (aer_excess_balance_cost bank) ip yn mass scalar cap bound radial).
have gap := @aer_excess_initial_gap R a b C A Z dA f D Y H J bank x h price I fee
  ix (andP length).1 ip pn small source pay high low.
have [zn za] := andP (aer_excess_balance_order bank ix).
exact (@aer_excess_initial_single R C0 M L0 I (Z x) U level p c1 m1 l1 (ltW ip)
  level0 (introT andP (conj zn (le_trans za high))) moment big gap).
Qed.
End ExcessInitialStart.
