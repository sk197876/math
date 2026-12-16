(** OpenAI (2026), Section 5. Initial data for the traversals. *)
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

From OpenAI2026aer Require Import ExcessState ExcessInitialStart
  ExcessSplitList ExcessInitialWells.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessInitialState.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).
Variables (a b C : R) (A Z dA f D Y H J : R -> R).
Local Notation path := (fun t => a <= t <= b).
Hypothesis bank : @aer_excess_balance R a b C A Z dA f D Y H J.


Variables (x L0 C0 M p a0 min0 k r g : R) (I level : R -> R).
Local Notation h := ((8*L0)^-1).
Local Notation d := ((8*C0)^-1).
Local Notation w := (d/(8*M)).
Local Notation price := (2*L0*I x).
Local Notation fee := (w*d*I x).
Local Notation past := (fun t => a <= t <= x).
Hypotheses (l1 : 1 <= L0) (c1 : 1 <= C0) (m1 : 1 <= M)
  (ip : 0 < I x) (ix : path x)
  (level0 : 2 <= a0) (reach : a0 <= level x <= 2*a0) (big : 1+@aer_excess_initial_allowance R C0 M L0 <= p)
  (high : A x <= I x)
  (source : forall t, past t -> f t <= price).

Variables (P Q : nat) (X : metricType R) (U : seq X -> R -> R) (lists : R -> set X)
  (small large : 'I_Q.+1 -> X).
Local Notation label := (exists L : 'I_Q.+1 -> bool,
  (forall c, exists i, L i = c) /\
  forall i j, L i != L j -> r <= mdist (large i) (large j)).
Local Notation covers W :=
  (forall i, exists v, v \in W /\ mdist (large i) v <= Q.+1%:R*r+g).
Local Notation state := (@aer_excess_state R X P Q x a0 min0 k level I Z f U lists).
Hypotheses (kn : 0 <= k) (pp : 1 <= min0) (base : min0 <= p)
  (enough : 1+2*(M+1) <= p) (p1 : (1 <= P)%N)
  (rn : 0 <= r) (inner : forall i, lists x (small i))
  (match0 : forall i, exists j, mdist (large i) (small j) <= g)
  (history : label -> Z x <= (a0^+P)^-1*I x)
  (moment : forall W : seq X, uniq W -> (0 < size W <= Q.+1)%N -> covers W ->
    U W x <= M*I x)
  (earlier : forall W : seq X, uniq W -> size W = 1%N -> covers W ->
    forall t, past t -> x-h <= t -> I x/4 <= A t ->
    A t <= C0*(D t+Y t)+I x/8 /\
    exists V error, [ /\ V <= M*I x, error <= d*I x/2 &
      4*w*D t <= H t+4*w^+2*V+2*w*error ]).

(** Source for [aer_excess_initial_state]: blueprint ex:initialization
    and ex:bands. The moment on the enlarged ball controls
    both initial configurations. Only a singleton needs the
    preceding radial estimate. *)
Theorem aer_excess_initial_state :
    exists W : seq X, (0 < size W <= Q.+1)%N /\ state W p x.
Proof.
have [W [uq size0 rep near0 split0]] :=
  @aer_excess_initial_wells R X Q.+1 small large ord0 r g rn match0.
have paid := @moment W uq size0 near0.
have source0 (many : (1 < size W)%N) := history (split0 many).
exists W; split=> //; constructor=> //.
- exact (andP size0).2.
- move=> y wy; have [i eqn] := rep _ wy.
  exists (small i); split; first exact (inner i).
  rewrite eqn mdistxx.
  exact (mulr_ge0 (mulr_ge0 (le_trans ler01 (le_trans pp base)) kn) (sqrtr_ge0 _)).
- case: (ltnP 1 (size W))=> count.
  - have zn := (andP (aer_excess_balance_order bank ix)).1.
    exact (@aer_excess_initial_multiple R M P (I x) (Z x) (U W x) (level x) a0 p
      p1 level0 reach (ltW ip) zn paid (le_trans ler01 m1) enough (source0 count)).
  have one : size W = 1%N by apply/eqP; rewrite eqn_leq count (andP size0).1.
  have lo : 1 <= level x := le_trans (le_trans (ler1n R 2) level0) (andP reach).1.
  exact (@aer_excess_initial_start R a b C A Z dA f D Y H J bank x L0 C0 M (I x)
    (U W x) (level x) p l1 c1 m1 ip ix lo big high paid source
    (@earlier W uq one near0)).
move=> many; split; first exact (source0 many).
by move=> t /andP[xt tx]; have := le_lt_trans xt tx; rewrite ltxx.
Qed.
End ExcessInitialState.
