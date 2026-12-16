(** OpenAI (2026), Lemmas 5.2 and 5.5. Restriction to a traversal. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From OpenAI2026aer Require Import ExcessFuture ExcessControl ExcessLevels
  ExcessSpeed ExcessRootScale ExcessGrowthRate ExcessGrowthPay ExcessRun
  ExcessBank ExcessFree ExcessPath.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessRegularPath.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).
Variables (u a b e T a0 K r L0 Q C : R) (A W I : line -> line)
  (Z dA f D Y H J : R -> R).
Local Notation path := (fun t => a <= t <= e).
Local Notation level := (fun t => 2*t-L (I t)).
Hypotheses (kn : 0 <= K) (ua : u <= a) (a0n : 0 <= a0)
  (run : @aer_excess_run R a b T a0 K r L0 A W e I)
  (bank : @aer_excess_balance R u b Q A Z dA f D Y H J)
  (reserve : forall t, path t -> J t <= I t/4)
  (speed : forall t v, path t -> path v ->
    `|level t-level v| <= C* `|t-v| /\
    `|f t/I t-f v/I v| <= C* `|t-v|).
Variables (P : nat) (multi : bool) (x y B C0 c0 : R) (G : R -> R).
Local Notation band := (fun t => x <= t <= y).
Local Notation past := (fun t => a <= t <= y).
Local Notation err := (fun t => ((level t)^+P)^-1*I t).
Local Notation price := (fun t => ((L (level t))^+2)/(level t)).

(** Source for [aer_excess_regular_path]: blueprint ex:bands.
    The terminal time may precede the end of the run.
    In the history estimate the intermediate point
    belongs to the shorter interval as well. *)
Theorem aer_excess_regular_path :
    a <= x < y -> y <= e -> level x = B -> level y = 2*B ->
    (forall t, band t -> B <= level t <= 2*B) ->
    (forall t, band t -> 0 <= G t) ->
    (forall t, band t -> A t <= C0*(D t+Y t)+err t) ->
    (multi -> Z a <= (a0^+P)^-1*I a) ->
    (multi -> forall t, past t -> f t <= err t) ->
    (multi -> forall t, band t -> f t+c0* price t*G t <= err t) ->
    @aer_excess_path R multi P a x y a0 B K C C0 c0 Q
      level I A Z dA f D Y G.
Proof.
move=> times ye start finish on pos scalar initial before transition.
have inc t (it : band t) : past t :=
  introT andP (conj (le_trans (andP times).1 (andP it).1) (andP it).2).
have full t (it : past t) : path t :=
  introT andP (conj (andP it).1 (le_trans (andP it).2 ye)).
have whole t (it : past t) : u <= t <= b :=
  introT andP (conj (le_trans ua (andP it).1)
    (le_trans (andP (full _ it)).2 (andP (aer_excess_run_time run)).2)).
have env := aer_excess_run_envelope run.
have hp := aer_excess_run_value run.
constructor.
- exact times.
- exact (conj start finish).
- exact on.
- move=> t it; have low := (andP (aer_excess_run_levels run (full _ it))).1.
  by move: a0n; lra.
- move=> t it; exact (conj (aer_excess_balance_order bank (whole _ it))
    (aer_excess_envelope_order env (full _ it))).
- move=> t it.
  by rewrite subKr (real_exponential_logarithm laws
    (aer_excess_envelope_positive env hp (full _ it))).
- by move=> t it; exact (aer_excess_level_continuity env hp (full _ it)).
- by move=> t it; exact (aer_excess_continuous env (full _ it)).
- by move=> t it; exact (aer_excess_balance_first bank (whole _ it)).
- by move=> t it; exact (aer_excess_balance_second bank (whole _ it)).
- by move=> t it; have [_ le _] := aer_excess_balance_slope bank (whole _ it).
- by move=> t v it iv; exact (@speed t v (full _ it) (full _ iv)).1.
- by move=> t v it iv; exact (@speed t v (full _ it) (full _ iv)).2.
- move=> t it gap.
  have der := aer_excess_balance_first bank (whole _ it).
  have [p [pp free]] := aer_excess_free_interval env (full _ it)
    (real_derivative_continuous_at der) gap.
  by exists p; split=> // v iv; exact (free v (full _ iv)).
- move=> t v it iv tv.
  exact (aer_excess_envelope_history env kn hp (full _ it) (full _ iv) tv).
- move=> t it; have [_ dn yn _ _] := aer_excess_balance_terms bank (whole _ (inc _ it)).
  by split=> //; exact (pos t it).
- move=> t it; have iv := whole _ (inc _ it).
  have [_ _ _ _ jn] := aer_excess_balance_terms bank iv.
  by rewrite (aer_excess_balance_source bank iv) lerBlDr lerDl.
- move=> t it; have iv := inc _ it.
  have [_ _ low] := aer_excess_balance_slope bank (whole _ iv).
  by apply: (le_trans _ low); rewrite lerD2l lerN2; exact (@reserve _ (full _ iv)).
- exact scalar.
- exact initial.
- exact before.
exact transition.
Qed.
End ExcessRegularPath.
