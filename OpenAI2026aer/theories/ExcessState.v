(** OpenAI (2026), Lemma 5.5. Data retained at a merger. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import ExcessBarrier ExcessMerger ExcessMergePair.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessState.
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

(** Source for [aer_excess_state]: blueprint ex:bands.
    The preceding source estimate is needed only while
    more than one group remains. It concerns a half-open
    interval, so several mergers can occur at one time. *)
Record aer_excess_state (W : seq X) (p t : R) : Prop := {
  aer_excess_state_unique : uniq W;
  aer_excess_state_size : (size W <= Q.+1)%N;
  aer_excess_state_price : A <= p;
  aer_excess_state_group : forall w, w \in W ->
    exists x, lists t x /\ mdist w x <= tol p t;
  aer_excess_state_moment : 0 <= F (multi W) p (a t) (I t) (Z t) (U W t);
  aer_excess_state_history : multi W ->
    Z v <= (a0^+P)^-1*I v /\ forall u, v <= u < t -> f u <= err u
}.

Variables (W : seq X) (p t C S : R).
Local Notation G := (S* p*Num.sqrt (I t)).
Local Notation b := (next p S C).

(** Source for [aer_excess_state_merge]: blueprint eq:ex:merge-rule.
    The surviving wells retain their representatives.
    Only the pointwise distance estimate, integrated
    against the Gaussian, is used to pay for the change. *)
Theorem aer_excess_state_merge x y :
    1 <= A -> 0 <= h -> 0 <= C -> 1 <= S ->
    64 <= a t -> 0 <= Z t <= I t -> 0 <= U W t ->
    aer_excess_state W p t ->
    x \in W -> y \in W -> x != y -> mdist x y <= G ->
    (forall V, uniq V -> (0 < size V < size W)%N ->
      (forall z, z \in W -> exists w, w \in V /\ mdist z w <= G) ->
      U V t <= C*(U W t+S^+2* p^+2*I t)) ->
    exists V, (0 < size V < size W)%N /\ aer_excess_state V b t.
Proof.
move=> a1 hn cn s1 high zi un state wx wy ne close transport.
have [uq size0 low rep old history] := state.
have [distinct count sub kept] := @aer_excess_merge_remove X W x y uq wx wy ne.
pose V := rem x W.
have p1 := le_trans a1 low.
have pn := le_trans ler01 p1.
have sn := le_trans ler01 s1.
have extra : p <= b.
  rewrite /aer_excess_merge_coefficient lerDl.
  exact (mulr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 3) cn) (sqr_ge0 S)) (exprn_ge0 _ pn)).
have tol0 := ler_wpM2r (sqrtr_ge0 (I t)) (ler_wpM2r hn extra).
have many : multi W := leq_ltn_trans (andP count).1 (andP count).2.
have route z (wz : z \in W) : exists w, w \in V /\ mdist z w <= G.
  have [w [vw pair0]] := kept z wz.
  exists w; split=> //.
  case: pair0=> [->|[-> ->]] //.
  rewrite mdistxx.
  exact (mulr_ge0 (mulr_ge0 sn pn) (sqrtr_ge0 _)).
have bound := transport V distinct count route.
exists V; split=> //; constructor.
- exact distinct.
- exact (leq_trans (ltnW (andP count).2) size0).
- exact (le_trans low extra).
- move=> w vw; have [z [az gap]] := rep w (sub _ vw).
  by exists z; split=> //; exact (le_trans gap tol0).
- rewrite many in old.
  exact (@aer_excess_merger R p S C (multi V) (a t) (I t) (Z t) (U W t) (U V t)
    p1 s1 cn high zi un old bound).
by move=> _; exact (history many).
Qed.
End ExcessState.
