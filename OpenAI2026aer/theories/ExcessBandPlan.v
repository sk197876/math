(** OpenAI (2026), Lemma 5.5. Selection of a band. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import ExcessMaximum.

From OpenAI2026aer Require Import ExcessCrossing SignedExcessRates
  SeparationScale BandChoice GridLevels ExcessBarrier ExcessMerger
  ExcessSchedule ExcessMergeRate ExcessBandCap.
From Federer Require Import RealPower.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessBandPlan.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).



Variables (Q : nat) (T H : R) (N : nat) (B : nat -> R) (eps C d : R).
Local Notation pow := (@real_power R).
Local Notation x := (@aer_signed_rate R Q.+1 T).
Local Notation a0 := (x^+2).
Local Notation c := (4^+Q*H).
Local Notation cap := (@aer_excess_band_cap R Q T H N B).
Local Notation X := (@aer_iterated_exp R).
Local Notation b := (@aer_separation_scale R Q).
Local Notation next := (@aer_excess_merge_coefficient R).

Variables (v e : R) (a : line -> line).
Local Notation path := (fun t => v <= t <= e).
Hypotheses (ep : 0 < eps) (hp : 0 <= H) (cn : 0 <= C) (dn : 0 <= d)
  (wide : 3*C+2*d <= H) (xp : 2 <= x)
  (ln : 1 <= L a0) (high : X (Q * 2)%N 0 <= (L a0)^+3)
  (bands : @aer_band_spacing R Q T c (eps/2) B)
  (single : Q.+1 = 1%N -> x^+N <= pow (B 0%N) eps)
  (ve : v <= e)
  (ca : forall t, path t -> {for t, continuous a})
  (ends : a v <= a0+a0 /\ a e = T/2)
  (floor0 : forall t, path t -> a0 <= a t).

Variables (W : Type) (count : W -> nat) (good : W -> R -> R -> Prop)
  (out : nat -> Prop).
Hypotheses
  (cost : forall w p l, good w p l -> 0 <= p)
  (attempt : forall i w p l u r, (i <= Q)%N -> (0 < count w)%N ->
    good w p l -> p <= pow (B i) eps -> 1 < B i -> B i <= T ->
    a v <= B i/2 -> path l -> l <= u < r -> r <= e ->
    a u = B i -> a r = 2*B i ->
    (forall t, l <= t <= r -> a t <= 2*B i) ->
    (forall t, u <= t <= r -> B i <= a t) ->
    out i \/ exists w1 t, [ /\ (0 < count w1 < count w)%N,
      good w1 (next p (E (d*b (2*B i))) C) t & l <= t <= r ]).

(** Source for [aer_excess_band_plan]: blueprint ex:bands.
    The band chosen for a contact may depend on the
    merger times. The coefficients in the price are
    uniform over the original family of bands. *)
Theorem aer_excess_band_plan :
    (exists w p, [ /\ (0 < count w <= Q.+1)%N, good w p v & p <= cap 0%N ]) ->
    exists i, (i <= Q)%N /\ out i.
Proof.
move=> init.
have ap := exprn_gt0 2 (lt_le_trans (ltr0n R 2) xp).
have [start rate last levels _] := bands.
have room i (iq : (i <= Q)%N) := @aer_grid_levels R x B Q T a0 xp
  (lexx _) start rate last levels i iq.
have size i (iq : (i <= Q)%N) : a v <= B i/2.
  have [_ _ le _] := room _ iq.
  exact (le_trans ends.1 le).
have top i (iq : (i <= Q)%N) : 2*B i <= a e.
  by have [_ _ _ le] := room _ iq; rewrite ends.2 ltW.
have pos i (iq : (i <= Q)%N) := (levels i iq).1.
have gap i (iq : (i < Q)%N) := (levels i (leq_trans (leqnSn _) iq)).2 iq.
have first : a v <= B 0%N by have := size _ (leq0n _); have := pos _ (leq0n _); lra.
apply: (@aer_excess_schedule R Q B v e a ca pos gap top W count good cap out _ ve first init).
move=> i w p l u r iq wp valid bound il ur re lo hi before after.
have [big _ _ full] := room i iq.
have large : B i <= T by lra.
have step := @aer_excess_band_allowance R Q T H N B eps ep hp ap ln bands single i iq.
case: (@attempt i w p l u r iq wp valid (le_trans bound step) big large
  (size i iq) il ur re lo hi before after)=> [done0|[z [t [less ok it]]]].
- by left.
right; exists z,(next p (E (d*b (2*B i))) C),t; split=> // lt0.
have pt : path t by rewrite (le_trans (andP il).1 (andP it).1) (le_trans (andP it).2 re).
exact (@aer_excess_band_merger R Q T H N B eps C d hp cn dn wide ap ln high bands
  i (2*B i) p lt0 (introT andP (conj (le_trans (@floor0 _ pt) (before _ it)) (lexx _)))
  (introT andP (conj (@cost _ _ _ valid) bound))).
Qed.
End ExcessBandPlan.
