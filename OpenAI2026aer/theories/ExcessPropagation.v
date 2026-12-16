(** OpenAI (2026), Section 5. Propagation between consecutive mergers. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From Federer Require Import ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import RadialDifferentiation InwardBarrier ExcessSupport
  ContactPotential GaussianDifferentiation ExcessBarrier ExcessBarrierComparison
  ExcessFuture ExcessFree ExcessRun ExcessBank ExcessReserve ExcessBarrierControl
  ExcessRunBarrier ExcessRepresentation ExcessStage ExcessState ExcessStageEnd.
From mathcomp Require Import realfun.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessPropagation.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).
Variables (X : metricType R) (n0 : nat) (V : seq X) (b h S : R).
Local Notation multi := (1 < size V)%N.
Local Notation p := (@aer_excess_offset R multi).
Local Notation q := (@aer_excess_offset_rate R multi).
Local Notation B := (@aer_excess_inverse_coefficient R b).
Local Notation F := (@aer_excess_barrier R multi b).
Variables (P : nat) (C K Q l r u v z e T L0 a0 radius : R)
  (I A W Z dA f D Y R0 J G : line -> line)
  (U0 : seq X -> line -> line) (lists : R -> set X) (ready : R -> R -> Prop).
Local Notation U := (U0 V).
Local Notation a := (fun t => 2*t-L (I t)).
Local Notation val0 := (fun t : line => (F (a t) (I t) (Z t) (U t) : line)).
Local Notation cost := (fun t => ((a t)^+P)^-1*I t).
Local Notation w := (fun t => (B (a t))^-1).
Local Notation path := (fun t => v <= t <= e).
Local Notation stage := (fun t => l <= t <= r).
Local Notation prior t :=
  (forall y, l <= y <= t -> U y <= (B (a y)+1)*I y).
Hypotheses (run : @aer_excess_run R v z T a0 K radius L0 A W e I)
  (bank : @aer_excess_balance R u z Q A Z dA f D Y R0 J)
  (uv : u <= v) (vl : v <= l) (lr : l <= r) (re : r <= e)
  (p4 : (4 <= P)%N) (large : 10 <= K) (cn : 0 <= C)
  (low : 32*(C+1) <= a0)
  (rate : forall t, path t -> `|f t| <= C*I t)
  (pay : forall t, path t -> J t <= cost t).

Local Notation tol := (fun t => b*h*Num.sqrt (I t)).
Local Notation represented := (fun t => forall p, p \in V ->
  exists x, lists t x /\ mdist p x <= tol t).
Local Notation state := (@aer_excess_state R X P n0 v a0 (32*(C+1)) h a I Z f U0 lists).
Local Notation values := (@aer_excess_stage_values R X P a I f V l r G D ready).
Local Notation comp := (fun t H : R =>
  ((multi = false -> H = 0) /\
    (multi -> 0 <= G t /\ 40 <= a t/64*G t /\ f t+G t*H <= cost t))).
Hypotheses (hp : 0 < h) (wide : 4*h < S)
  (first : state V b l)
  (cu : forall t, stage t -> {for t, continuous U})
  (gap : forall t, stage t -> forall p q, p \in V -> q \in V -> p != q ->
    S*b*Num.sqrt (I t) <= mdist p q)
  (covered : forall t, stage t -> U t <= 2*b*I t ->
    forall x, lists t x -> exists p, p \in V /\ mdist p x <= tol t)
  (overlap : forall t, stage t -> exists h, 0 < h /\
    forall u, stage u -> `|u-t| < h ->
    (forall x, lists t x -> exists y, lists u y /\ mdist x y <= tol t) /\
    (forall y, lists u y -> exists x, lists t x /\ mdist y x <= tol t))
  (moment : forall t, stage t -> U t <= 2*b*I t -> represented t ->
    exists dU H, [ /\ 0 <= H <= D t, diff U t dU,
      dU <= 2*D t+(10*H+cost t),
      4*w t*D t <= R0 t+4*(w t)^+2*U t+2*w t*(10*H+cost t) &
      comp t H /\ ready t H ]).

(** Source for [aer_excess_propagation]: blueprint ex:barrier
    and ex:bands. The separation inequality is weak at
    the final time. It suffices to keep the groups distinct. *)
Theorem aer_excess_propagation :
    state V b r /\ exists A0, values A0.
Proof.
have inc t (it : stage t) : path t := introT andP
  (conj (le_trans vl (andP it).1) (le_trans (andP it).2 re)).
have env := aer_excess_run_envelope run.
have last := aer_excess_run_value run.
have ip t (it : stage t) := aer_excess_envelope_positive env last (inc _ it).
have big := aer_excess_state_price first.
have one : 1 <= 32*(C+1) by rewrite mulrDr mulr1; move: cn; lra.
have b1 := le_trans one big.
have bp := lt_le_trans ltr01 b1.
have root t (it : stage t) : 0 < Num.sqrt (I t) by rewrite sqrtr_gt0; exact (ip _ it).
have tp t (it : stage t) : 0 < tol t := mulr_gt0 (mulr_gt0 bp hp) (root _ it).
have ct t (it : stage t) : {for t, continuous (tol : line -> line)}.
  apply: cvgM; first exact: cvg_cst.
  exact (@continuous_comp line line line I (@Num.sqrt R) t
    (aer_excess_continuous env (inc _ it)) (@sqrt_continuous R _)).
have apart t (it : stage t) p q (wp : p \in V) (wq : q \in V) :
    mdist p q <= 4*tol t -> p = q.
  move=> short; apply/eqP; apply/negP=> neq.
  have hi := le_trans (@gap _ it p q wp wq (introT negP neq)) short.
  have eqn : 4*tol t = 4*h*b*Num.sqrt (I t) by ring.
  by rewrite eqn (ler_pM2r (root t it)) (ler_pM2r bp) leNgt wide in hi.
have weak t (it : stage t) (u0 : U t <= (B (a t)+1)*I t) : U t <= 2*b*I t.
  have a1 := le_trans (le_trans one low) (andP (aer_excess_run_levels run (inc _ it))).1.
  have [_ _ _ _ ab] := @aer_excess_barrier_coefficient R b (a t) C cn a1 big.
  apply: (le_trans u0); apply: (ler_wpM2r (ltW (ip _ it))).
  by have := (andP ab).2; lra.
have [move0 all] := @aer_excess_stage R multi b P C K Q l r u v z e T L0 a0 radius
  I A W Z U dA f D Y R0 J G run bank uv vl re p4 large cn big low rate pay cu
  (aer_excess_state_moment first) X [set x | x \in V] lists tol ready
  (aer_excess_state_group first) tp ct apart
  (fun t it bound => @covered _ it (weak _ it bound)) overlap
  (fun t it bound => @moment _ it (weak _ it bound)).
split; last exact all.
exact (@aer_excess_stage_end R X P n0 v a0 (32*(C+1)) h a I Z f U0 lists
  V b l r G D ready lr first move0 all).
Qed.
End ExcessPropagation.
