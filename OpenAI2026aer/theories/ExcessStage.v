(** OpenAI (2026), Section 5. Estimates on a fixed stage. *)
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
  ExcessRunBarrier ExcessRepresentation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessStage.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).
Variables (multi : bool) (b : R).
Local Notation p := (@aer_excess_offset R multi).
Local Notation q := (@aer_excess_offset_rate R multi).
Local Notation B := (@aer_excess_inverse_coefficient R b).
Local Notation F := (@aer_excess_barrier R multi b).
Variables (P : nat) (C K Q l r u v z e T L0 a0 radius : R)
  (I A W Z U dA f D Y R0 J G : line -> line).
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
  (big : 32*(C+1) <= b) (low : 32*(C+1) <= a0)
  (rate : forall t, path t -> `|f t| <= C*I t)
  (pay : forall t, path t -> J t <= cost t)
  (cu : forall t, stage t -> {for t, continuous U})
  (initial : 0 <= val0 l).

Variables (X : metricType R) (wells : set X) (lists : R -> set X)
  (tol : line -> line) (ready : R -> R -> Prop).
Local Notation represented := (fun t => forall p, wells p ->
  exists x, lists t x /\ mdist p x <= tol t).
Hypotheses
  (first : represented l)
  (tp : forall t, stage t -> 0 < tol t)
  (ct : forall t, stage t -> {for t, continuous tol})
  (gap : forall t, stage t -> forall p q, wells p -> wells q ->
    mdist p q <= 4*tol t -> p = q)
  (covered : forall t, stage t -> U t <= (B (a t)+1)*I t ->
    forall x, lists t x -> exists p, wells p /\ mdist p x <= tol t)
  (overlap : forall t, stage t -> exists h, 0 < h /\
    forall u, stage u -> `|u-t| < h ->
    (forall x, lists t x -> exists y, lists u y /\ mdist x y <= tol t) /\
    (forall y, lists u y -> exists x, lists t x /\ mdist y x <= tol t)).
Local Notation comparison := (fun t H : R =>
  ((multi = false -> H = 0) /\
    (multi -> 0 <= G t /\ 40 <= a t/64*G t /\ f t+G t*H <= cost t))).
Hypothesis moment : forall t, stage t -> U t <= (B (a t)+1)*I t ->
    represented t ->
    exists dU H, [ /\ 0 <= H <= D t, diff U t dU,
      dU <= 2*D t+(10*H+cost t),
      4*w t*D t <= R0 t+4*(w t)^+2*U t+2*w t*(10*H+cost t) &
      comparison t H /\ ready t H ].

Local Lemma excess_stage_rep t : stage t -> prior t -> represented t.
Proof.
move=> /andP[lt0 tr] bound.
have inc y (iy : l <= y <= t) : stage y :=
  introT andP (conj (andP iy).1 (le_trans (andP iy).2 tr)).
apply: (@aer_excess_representation R X l t wells lists tol lt0 first
  (fun y iy => @tp _ (inc y iy)) (fun y iy => @ct _ (inc y iy))
  (fun y iy => @gap _ (inc y iy))
  (fun y iy => @covered y (inc y iy) (bound _ iy))).
move=> y iy; have [h [hp join]] := @overlap _ (inc y iy).
by exists h; split=> // x ix; exact (join _ (inc x ix)).
Qed.

(** Source for [aer_excess_stage]: blueprint eq:ex:comparison,
    eq:ex:transition and ex:bands. The comparison and the
    representation persist together. Once established, they
    supply the transition estimate at both endpoints too. *)
Theorem aer_excess_stage :
    (forall t, stage t -> 0 <= val0 t /\ represented t) /\
    exists H : R -> R, forall t, stage t ->
      [ /\ 0 <= H t <= D t, comparison t (H t) & ready t (H t) ].
Proof.
have barrier t (it : stage t) : 0 <= val0 t.
  have [lt0 tr] := andP it.
  have inc y (iy : l <= y <= t) : stage y :=
    introT andP (conj (andP iy).1 (le_trans (andP iy).2 tr)).
  apply: (@aer_excess_run_barrier R multi b P C K Q l t u v z e T L0 a0 radius
    I A W Z U dA f D Y R0 J G run bank uv vl lt0 (le_trans tr re) p4 large
    cn big low rate pay (fun y iy => @cu _ (inc y iy)) _ initial).
  move=> y /andP[ly yt] bound.
  have iy := inc y (introT andP (conj ly (ltW yt))).
  have [dU [H [le der step rad [gain _]]]] :=
    @moment y iy (bound y (introT andP (conj ly (lexx _)))) (excess_stage_rep iy bound).
  by exists dU,H; split.
have high t (it : stage t) : U t <= (B (a t)+1)*I t.
  have path0 : path t by rewrite (le_trans vl (andP it).1) (le_trans (andP it).2 re).
  have bt : u <= t <= z by rewrite (le_trans uv (andP path0).1)
    (le_trans (andP path0).2 (andP (aer_excess_run_time run)).2).
  have ip := aer_excess_envelope_positive (aer_excess_run_envelope run)
    (aer_excess_run_value run) path0.
  have zn := (andP (aer_excess_balance_order bank bt)).1.
  have a1 := le_trans low (andP (aer_excess_run_levels run path0)).1.
  have [_ _ offset _] := @aer_excess_barrier_offset R multi (a t) C cn a1.
  have one : 1 <= a t.
    rewrite mulrDr mulr1 in a1; have := mulr_ge0 (ler0n R 32) cn; lra.
  have [high _ _ _ _] := @aer_excess_barrier_coefficient R b (a t) C cn one big.
  apply: (@aer_excess_barrier_minorant R multi b (a t) (I t) (Z t) (U t) zn high offset).
  by apply: (le_trans _ (barrier _ it)); rewrite oppr_le0 ltW.
have rep t (it : stage t) : represented t.
  apply: (excess_stage_rep it)=> y iy.
  by apply: high; rewrite (andP iy).1 (le_trans (andP iy).2 (andP it).2).
split; first by move=> t it; split; [exact (barrier _ it)|exact (rep _ it)].
have response t : exists H, stage t -> [ /\ 0 <= H <= D t, comparison t H & ready t H ].
  case: (boolP (stage t))=> it; last by exists 0.
  have [dU [H [le _ _ _ [cmp ok]]]] := @moment t it (high _ it) (rep _ it).
  by exists H; split.
by have [H supply] := choice response; exists H.
Qed.
End ExcessStage.
