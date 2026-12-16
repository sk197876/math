(** OpenAI (2026), Lemma 5.3. The interval before the threshold. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessInitialGap.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).
Variables (a b C : R) (A Z dA f D Y H J : R -> R).
Local Notation path := (fun t => a <= t <= b).
Hypothesis bank : @aer_excess_balance R a b C A Z dA f D Y H J.

(** Source for [aer_excess_initial_slope]: blueprint ex:initialization.
    The upper bound for the signed source controls the
    drop from the value at the threshold. *)
Lemma aer_excess_initial_slope x y L0 :
    path x -> path y -> x <= y ->
    (forall t, x <= t < y -> f t <= L0) ->
    Z y-Z x <= L0*(y-x).
Proof.
move=> ix iy xy high.
have full t (it : x <= t <= y) : path t := introT andP
  (conj (le_trans (andP ix).1 (andP it).1) (le_trans (andP it).2 (andP iy).2)).
have der t (it : x <= t <= y) := aer_excess_balance_second bank (full _ it).
apply: (@aer_excess_slope R x y L0 Z xy
  (fun t it => real_derivative_continuous_at (der _ it)))=> t it.
exists (f t); split; first exact (high _ it).
exists Z,1; split=> //.
exact (der t (introT andP (conj (andP it).1 (ltW (andP it).2)))).
Qed.

(** Source for [aer_excess_initial_radial]: blueprint ex:initialization.
    Retain the reference charge on the portion where the
    tilt is small. Neither positive contribution needs a
    separate regularity assumption. *)
Lemma aer_excess_initial_radial x y p :
    path x -> path y -> x <= y ->
    (forall t, x <= t < y -> p <= H t+C*Y t) ->
    p*(y-x) <= A y-Z y.
Proof.
move=> ix iy xy low.
have full t (it : x <= t <= y) : path t := introT andP
  (conj (le_trans (andP ix).1 (andP it).1) (le_trans (andP it).2 (andP iy).2)).
pose F := fun t => Z t-A t.
have der t (it : x <= t <= y) : diff F t (f t-dA t) :=
  has_real_curve_derivative_subtract (aer_excess_balance_second bank (full _ it))
    (aer_excess_balance_first bank (full _ it)).
have bound : F y-F x <= -p*(y-x).
  apply: (@aer_excess_slope R x y (-p) F xy
    (fun t it => real_derivative_continuous_at (der _ it)))=> t it.
  have it0 := introT andP (conj (andP it).1 (ltW (andP it).2)).
  exists (f t-dA t); split.
  - have [step _ _] := aer_excess_balance_slope bank (full _ it0).
    by have := low t it; lra.
  by exists F,1; split=> //; exact (der _ it0).
have hi := (andP (aer_excess_balance_order bank ix)).2.
by rewrite /F mulNr in bound; lra.
Qed.

Variables (x h L0 I p : R).
Hypotheses (ix : path x) (hp : 0 < h) (ip : 0 < I)
  (ln : 0 <= L0) (size : L0*h <= I/4)
  (source : forall t, a <= t <= x -> f t <= L0)
  (pay : forall t, a <= t <= x -> x-h <= t -> I/4 <= A t -> p <= H t+C*Y t).

(** Source for [aer_excess_initial_gap]: blueprint ex:initialization.
    When the accumulated source is large at the threshold,
    it is large throughout the preceding interval. This
    both supplies the mass lower bound and ensures that
    the contact occurs before the interval begins. *)
Theorem aer_excess_initial_gap :
    A x <= I -> p*h <= I/2 -> p*h <= I-Z x.
Proof.
move=> cap cost.
case: (leP (Z x) (I/2))=> small; first by lra.
have step t (it : a <= t <= x) (near0 : x-h <= t) : I/4 <= Z t.
  have pt := introT andP (conj (andP it).1 (le_trans (andP it).2 (andP ix).2)).
  have le := @aer_excess_initial_slope t x L0 pt ix (andP it).2
    (fun u iu => @source u (introT andP (conj (le_trans (andP it).1 (andP iu).1)
      (ltW (andP iu).2)))).
  have diff0 := ler_wpM2l ln (ltac:(by lra) : x-t <= h).
  by move: size; lra.
have early : a <= x-h.
  rewrite leNgt; apply/negP=> later.
  have low := step a (introT andP (conj (lexx _) (andP ix).1)) (ltW later).
  by rewrite (aer_excess_balance_start bank).1 in low; move: ip; lra.
have less : x-h <= x by rewrite lerBlDr lerDl ltW.
have ih := introT andP (conj early (le_trans less (andP ix).2)).
have bound t (it : x-h <= t < x) : p <= H t+C*Y t.
  have full := introT andP (conj (le_trans early (andP it).1) (ltW (andP it).2)).
  have pt := introT andP (conj (andP full).1 (le_trans (andP full).2 (andP ix).2)).
  exact (@pay t full (andP it).1 (le_trans (step _ full (andP it).1)
    (andP (aer_excess_balance_order bank pt)).2)).
have gap := @aer_excess_initial_radial (x-h) x p ih ix less bound.
by rewrite subKr in gap; lra.
Qed.
End ExcessInitialGap.
