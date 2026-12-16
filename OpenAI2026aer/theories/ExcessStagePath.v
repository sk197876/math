(** OpenAI (2026), Lemma 5.5. The traversal after the last merger. *)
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

From OpenAI2026aer Require Import ExcessState ExcessStageEnd ExcessRegularPath.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessStagePath.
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

Variables (P j : nat) (X : metricType R) (S : seq X) (p l x y B C0 c0 M h : R)
  (U : seq X -> R -> R) (lists : R -> set X) (ready : R -> R -> Prop).
Local Notation multi := (1 < size S)%N.
Local Notation band := (fun t => x <= t <= y).
Local Notation stage := (fun t => l <= t <= y).
Local Notation gain := (fun t => c0*((L (level t))^+2/level t)).
Local Notation state := (@aer_excess_state R X P j a a0 M h level I Z f U lists).
Local Notation values := (@aer_excess_stage_values R X P level I f S l y gain D ready).
Local Notation err := (fun t => ((level t)^+P)^-1*I t).

(** Source for [aer_excess_stage_path]: blueprint ex:bands and
    pk:witnesses. The previous source estimate extends back
    beyond the stage where the band was found. *)
Theorem aer_excess_stage_path :
    a <= l -> l <= x < y -> y <= e -> level x = B -> level y = 2*B ->
    (forall t, band t -> B <= level t <= 2*B) ->
    (forall t, band t -> A t <= C0*(D t+Y t)+err t) ->
    state S p l -> (exists G, values G) ->
    exists G, [ /\
      @aer_excess_path R multi P a x y a0 B K C C0 c0 Q
        level I A Z dA f D Y G,
      multi = false -> forall t, band t -> G t = 0 &
      forall t, band t -> ready t (G t) ].
Proof.
move=> al times ye low hi within scalar start [G supply].
have inc t (it : band t) : stage t :=
  introT andP (conj (le_trans (andP times).1 (andP it).1) (andP it).2).
have pos t (it : band t) : 0 <= G t.
  by have [non _ _] := supply _ (inc _ it); exact (andP non).1.
have cost (more : multi) t (it : band t) : f t+gain t*G t <= err t.
  by have [_ [_ diff0] _] := supply _ (inc _ it); exact (diff0 more).2.2.
have early (more : multi) := (aer_excess_state_history start more).1.
have old := @aer_excess_stage_source R X P j a a0 M h level I Z f U lists
  S p l y gain D ready G start supply.
have range0 := introT andP (conj (le_trans al (andP times).1) (andP times).2).
exists G; split.
- exact (@aer_excess_regular_path R u a b e T a0 K r L0 Q C A W I Z dA f D Y H J
    kn ua a0n run bank reserve speed P multi x y B C0 c0 G range0 ye low hi within
    pos scalar early old cost).
- by move=> single t it; have [_ [one _] _] := supply _ (inc _ it); exact (one single).
by move=> t it; have [_ _ ok] := supply _ (inc _ it).
Qed.
End ExcessStagePath.
