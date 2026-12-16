(** OpenAI (2026), Proposition 5.4. The comparison along the envelope. *)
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
  ExcessFuture ExcessFree ExcessLevels ExcessRun ExcessBank ExcessReserve.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessRunBarrier.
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
  (moment : forall t, l <= t < r -> prior t ->
    exists dU H, [ /\ 0 <= H <= D t, diff U t dU,
      dU <= 2*D t+(10*H+cost t),
      4*w t*D t <= R0 t+4*(w t)^+2*U t+2*w t*(10*H+cost t) &
      (multi = false -> H = 0) /\
      (multi -> 0 <= G t /\ 40 <= a t/64*G t /\ f t+G t*H <= cost t) ]).

(** Source for [aer_excess_run_barrier]: blueprint
    eq:ex:comparison and eq:ex:bank. At a reset the
    reserved charge enters the inequality for the tilt.
    The reference charge remains in the slope of A. *)
Theorem aer_excess_run_barrier :
    0 <= val0 l -> 0 <= val0 r.
Proof.
have inc t (it : stage t) : path t := introT andP
  (conj (le_trans vl (andP it).1) (le_trans (andP it).2 re)).
have whole t (it : stage t) : u <= t <= z.
  have [vt te] := andP (inc _ it).
  by rewrite (le_trans uv vt) (le_trans te (andP (aer_excess_run_time run)).2).
have env := aer_excess_run_envelope run.
have hp := aer_excess_run_value run.
have ip t (it : stage t) := aer_excess_envelope_positive env hp (inc _ it).
have ao t (it : stage t) := aer_excess_envelope_order env (inc _ it).
have charge t (it : stage t) : 0 <= Q*Y t.
  have [_ _ yn _ _] := aer_excess_balance_terms bank (whole _ it).
  exact (mulr_ge0 (le_trans ler01 (aer_excess_balance_cost bank)) yn).
apply: (@aer_excess_barrier_comparison R multi b P C K l r I A Z U dA f D
  (fun t => Q*Y t) R0 G lr p4 large cn big _ ip _ _ _ cu _ _ charge _ _ _ moment).
- move=> t it; exact (le_trans low (andP (aer_excess_run_levels run (inc _ it))).1).
- move=> t it; have [zn za] := andP (aer_excess_balance_order bank (whole _ it)).
  by rewrite zn (le_trans za (ao _ it)).
- by move=> t it; exact (aer_excess_continuous env (inc _ it)).
- by move=> t it; exact (aer_excess_level_continuity env hp (inc _ it)).
- by move=> t it; exact (aer_excess_balance_second bank (whole _ it)).
- by move=> t it; exact (@rate _ (inc _ it)).
- move=> t it.
  have [_ _ _ _ jn] := aer_excess_balance_terms bank (whole _ it).
  have eqn := aer_excess_balance_source bank (whole _ it).
  have yn := charge _ it.
  by have := ao _ it; lra.
- move=> t it.
  have der := aer_excess_balance_first bank (whole _ it).
  apply: (@aer_excess_tangent_exists R l r K t I A (dA t) (ip _ it) der ao).
  move=> ne; have [s [sp free]] := aer_excess_free_interval env (inc _ it)
    (real_derivative_continuous_at der) ne.
  by exists s; split=> // y hy; exact (free y (inc _ hy)).
move=> t it reset.
have [first _ _] := aer_excess_balance_slope bank (whole _ it).
have eqn := aer_excess_balance_source bank (whole _ it).
have paid := @pay _ (inc _ it).
by split=> //; lra.
Qed.
End ExcessRunBarrier.
