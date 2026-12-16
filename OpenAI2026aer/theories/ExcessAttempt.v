(** OpenAI (2026), Lemma 5.5. Stop or merge on a band. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import ExcessBarrier ExcessMerger ExcessMergePair ExcessMergeTime ExcessState.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessAttempt.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

Variable X : metricType R.
Variables (P Q : nat) (v a0 A h : R) (a I Z f : R -> R)
  (U : seq X -> R -> R) (lists : R -> set X).
Local Notation F := (@aer_excess_barrier R).
Local Notation err := (fun t => ((a t)^+P)^-1*I t).
Local Notation multi := (fun w : seq X => (1 < size w)%N).
Local Notation tol := (fun p t => p*h*Num.sqrt (I t)).
Local Notation next := (@aer_excess_merge_coefficient R).


Variables (W : seq X) (p l r S C : R) (finish : Prop).
Local Notation G := (fun t => S* p*Num.sqrt (I t)).
Local Notation state := (@aer_excess_state R X P Q v a0 A h a I Z f U lists).
Local Notation stage := (fun t => l <= t <= r).
Local Notation separate t := (forall x y, x \in W -> y \in W -> x != y ->
  G t <= mdist x y).

Hypotheses (a1 : 1 <= A) (hn : 0 <= h) (s1 : 1 <= S) (cn : 0 <= C)
  (lr : l <= r) (start : state W p l)
  (cg : forall t, stage t -> {for t, continuous (G : line -> line)})
  (high : forall t, stage t -> 64 <= a t)
  (zs : forall t, stage t -> 0 <= Z t <= I t)
  (un : forall t, stage t -> 0 <= U W t)
  (transport : forall t, stage t -> forall V, uniq V -> (0 < size V < size W)%N ->
    (forall z, z \in W -> exists w, w \in V /\ mdist z w <= G t) ->
    U V t <= C*(U W t+S^+2* p^+2*I t))
  (full : forall t, stage t -> (forall u, l <= u <= t -> separate u) ->
    state W p t /\ (t = r -> finish)).

(** Source for [aer_excess_attempt]: blueprint eq:ex:merge-rule
    and ex:bands. At a first merger the old comparison
    applies through the endpoint. If the threshold is
    already reached at the start, use the initial state. *)
Theorem aer_excess_attempt :
    finish \/ exists V t,
      [ /\ (0 < size V < size W)%N, state V (next p S C) t & stage t ].
Proof.
case: (@aer_excess_merge_time R l r G lr cg X W (@mdist R X)).
- move=> apart; left.
  have ir : stage r by rewrite lr lexx.
  have sep u (iu : stage u) : separate u.
    by move=> x y wx wy ne; exact (ltW (apart u iu x y wx wy ne)).
  exact ((@full r ir sep).2 erefl).
move=> [t [x [y [it wx wy ne [close [before edge]]]]]].
have good : state W p t.
  case: (eqVneq l t)=> [<-|neq]; first exact start.
  have lt0 := (andP it).1.
  have lt1 : l < t by rewrite lt_neqAle neq lt0.
  suff sep : (forall u, l <= u <= t -> separate u) by exact (@full t it sep).1.
  move=> u iu.
  case: (eqVneq u t)=> [->|ne0]; first exact (edge lt1).
  have ut : l <= u < t by rewrite (andP iu).1 lt_neqAle ne0 (andP iu).2.
  by move=> y0 z h0 h1 n0; exact (ltW (before _ ut _ _ h0 h1 n0)).
have [V [less data]] := @aer_excess_state_merge R X P Q v a0 A h a I Z f U lists
  W p t C S x y a1 hn cn s1 (@high _ it) (@zs _ it) (@un _ it)
  good wx wy ne close (@transport _ it).
by right; exists V,t; split.
Qed.
End ExcessAttempt.
