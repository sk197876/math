(** OpenAI (2026), Section 5. The interval of usable Gaussian scales. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealPower RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import ExcessFuture ExcessControl ExcessLevels
  ExcessSpeed ExcessRootScale ExcessTruncate ExcessRun ExcessCellCost ExcessScalarUse ExcessRegularTime.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessWindow.

Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

Variables (T F b : R) (G : R -> R).
Local Notation pow := (@real_power R).
Local Notation B := (b*pow 2 (10-2)).
Local Notation a0 := (F^+2).
Local Notation W := (fun t => E t^+2*G (E t)).

(** Source for [aer_excess_window]: blueprint eq:ex:dilations
    and ex:initialization. The lower level a may precede
    the current level. The same two bounds then apply
    at and before the threshold. *)
Record aer_excess_window (a t : R) : Prop := {
  aer_excess_window_level : a0 <= a <= T;
  aer_excess_window_space : T*E t <= 1;
  aer_excess_window_charge : G (E t) <= B*E (-a);
  aer_excess_window_double : G (2*E t) <= B*E (-a)
}.

Variables (s v r e : R) (A I : line -> line).
Local Notation level := (fun t => 2*t-L (I t)).
Local Notation path := (fun t => L v <= t <= e).
Local Notation past := (fun t => L s <= t <= L v).
Local Notation run := (@aer_excess_run R (L v) (L r) T a0 10 F b A W e I).

(** Source for [aer_excess_clock]: blueprint ex:new-path and
    eq:ex:future. Here s and v denote radii. *)
Record aer_excess_clock : Prop := {
  aer_excess_clock_run : run;
  aer_excess_clock_size : 1 <= b;
  aer_excess_clock_start : 0 < s;
  aer_excess_clock_order : s <= v < r;
  aer_excess_clock_radius : r <= 1;
  aer_excess_clock_budget : forall z, s <= z <= 2*r -> G z <= E (-a0);
  aer_excess_clock_terminal : 1 <= T;
  aer_excess_clock_initial : 4 <= F;
  aer_excess_clock_gap : L T <= F/2
}.

(** Source for [aer_excess_window_constant]: blueprint eq:ex:dilations. *)
Lemma aer_excess_window_constant : 1 <= b -> 1 <= B /\ b <= B.
Proof.
move=> b1.
have high : 1 <= pow 2 (10-2).
  rewrite (real_power_positive_base _ (ltr0n R 2))
    -[leLHS](real_exponential_zero laws) real_exponential_order.
  apply: mulr_ge0; first by rewrite subr_ge0 ler_nat.
  by rewrite -real_logarithm_one real_logarithm_order ?ltr01 ?ltr0n ?ler1n.
have cmp := ler_peMr (le_trans ler01 b1) high.
exact (conj (le_trans b1 cmp) cmp).
Qed.

Hypothesis clock : aer_excess_clock.

(** Source for [aer_excess_clock_intervals]: blueprint ex:new-path. *)
Lemma aer_excess_clock_intervals :
    [ /\ 0 < v, 0 < r, L s <= L v, path (L v) & L v < L r ].
Proof.
have [sv vr] := andP (aer_excess_clock_order clock).
have sp := aer_excess_clock_start clock.
have vp := lt_le_trans sp sv.
have rp := lt_trans vp vr.
have [less _] := andP (aer_excess_run_time (aer_excess_clock_run clock)).
split=> //.
- by rewrite real_logarithm_order.
- by rewrite /path lexx (ltW less).
by rewrite ltNge real_logarithm_order // -ltNge.
Qed.

(** Source for [aer_excess_clock_room]: blueprint eq:ex:dilations.
    The available radii include those preceding the
    first contact with the threshold. *)
Lemma aer_excess_clock_room t : t <= e ->
    [ /\ 2*T*E t <= r, 2*E t <= r, T*E t <= 1 & E t <= r ].
Proof.
move=> te.
have [_ rp _ /andP[_ ve] _] := aer_excess_clock_intervals.
have t1 := aer_excess_clock_terminal clock.
have ep := ltW (real_exponential_positive laws t).
have xe := ler_peMl ep t1.
have lo := ler_peMl (mulr_ge0 (le_trans ler01 t1) ep) (ler1n R 2).
rewrite mulrA in lo.
have eqn := aer_excess_run_room (aer_excess_clock_run clock)
  (introT andP (conj ve (lexx e))).
have last : t+F < L r := le_lt_trans (lerD te (lexx F)) eqn.
have pay := @aer_excess_cell_room R T F t (L r) t1 (aer_excess_clock_initial clock)
  (aer_excess_clock_gap clock) last.
rewrite (real_exponential_logarithm laws rp) in pay.
have bound := le_trans lo pay.
split=> //.
- by rewrite -mulrA in pay; exact (le_trans (ler_wpM2l (ler0n R 2) xe) pay).
- exact (le_trans bound (aer_excess_clock_radius clock)).
exact (le_trans xe bound).
Qed.

(** Source for [aer_excess_current]: blueprint eq:ex:dilations.
    The current level carries the stronger bound
    at the undilated scale. *)
Theorem aer_excess_current t :
    path t -> aer_excess_window (level t) t /\ I t = E t^+2*E (-level t).
Proof.
move=> it; have entry := aer_excess_clock_run clock.
have [lo hi] := andP (aer_excess_run_levels entry it).
have [vp rp sv _ _] := aer_excess_clock_intervals.
have [_ room pay first] := aer_excess_clock_room (andP it).2.
have tp := lt_le_trans ltr01 (aer_excess_clock_terminal clock).
have bound : level t <= T by lra.
have second : 2*E t <= E (L r) by rewrite (real_exponential_logarithm laws rp).
have [ip same _ cost] := @aer_excess_regular_value R 10 b (L s) (L v) (L r) e T a0 F
  A W I sv entry t it.
have id0 : I t = E t^+2*E (-level t).
  by rewrite expr2 -!(real_exponential_add laws); apply: (eq_trans same); congr (E _); ring.
split; last exact id0.
constructor=> //; first by rewrite lo bound.
- rewrite /W id0 mulrCA (ler_pM2l (exprn_gt0 2 (real_exponential_positive laws _)))
    in cost.
  exact (le_trans cost (ler_wpM2r (ltW (real_exponential_positive laws _))
    (aer_excess_window_constant (aer_excess_clock_size clock)).2)).
exact (@aer_excess_dilation R T G (L v) (L r) 10 F b a0 e A I entry t 2 it (ler1n R 2) second).
Qed.

(** Source for [aer_excess_past]: blueprint ex:initialization. *)
Theorem aer_excess_past t :
    past t -> aer_excess_window a0 t /\ s <= E t <= v.
Proof.
move=> /andP[lo hi].
have [vp rp _ ix _] := aer_excess_clock_intervals.
have [[/andP[low cap] _ _ _] _] := aer_excess_current ix.
have [_ wide pay first] := aer_excess_clock_room (le_trans hi (andP ix).2).
have se : s <= E t by rewrite -[leLHS](real_exponential_logarithm laws
  (aer_excess_clock_start clock)) real_exponential_order.
have ev : E t <= v by rewrite -[leRHS](real_exponential_logarithm laws vp) real_exponential_order.
have er := le_trans first (ler_peMl (ltW rp) (ler1n R 2)).
have two := ler_peMl (ltW (real_exponential_positive laws t)) (ler1n R 2).
have bigger := ler_peMl (ltW (real_exponential_positive laws (-a0)))
  (aer_excess_window_constant (aer_excess_clock_size clock)).1.
have cost z (h : s <= z <= 2*r) := le_trans (aer_excess_clock_budget clock h) bigger.
split; last by rewrite se ev.
constructor=> //.
- by rewrite lexx (le_trans low cap).
- exact (cost _ (introT andP (conj se er))).
exact (cost _ (introT andP (conj (le_trans se two) (le_trans wide (ler_peMl (ltW rp) (ler1n R 2)))))).
Qed.
End ExcessWindow.
