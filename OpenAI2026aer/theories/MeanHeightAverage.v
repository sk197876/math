(** OpenAI (2026), Lemma 2.1(4) and Proposition 8.4.
    Comparison with the second moment in the larger ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction
  MeasureSubsetIntegral MeasureSubsetConstantIntegral MeasureIntegralUP
  MeasureAlmostUP MeasureAlmostBasic SummableRealFunctionUP SummableRealArithmetic
  RestrictedIntegralIdentity PartialFunctionUP PartialZeroExtension
  MeasureIntegralComparison.

From Federer Require Import MeasureIntegralGraphEquivalence PartialFunctionBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanHeightAverage.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypothesis mm : is_measure mu.
Variable D : set X.
Local Notation nu := (measure_restrict mu D).
Local Notation int f b := (is_measure_integral nu (real_total_integrand f) b%:E).
Hypothesis md : measure_measurable mu D.

(** Source for [aer_restricted_constant]: Federer (1969), 2.4.5,
    p. 83, and 2.4.10, p. 85. *)
Lemma aer_restricted_constant (H : R) :
  0 <= H -> mu D \is a fin_num ->
  int (fun _ => H) (H*fine (mu D)).
Proof.
move=> hp fin.
have hp' : (0 <= H%:E)%E by rewrite lee_fin.
have hi := measure_nonnegative_constant_subset_integral mm md hp'.
rewrite EFinM (fineK fin).
apply: (@measure_integral_graph_equivalent R X nu _ _ _ _
  ((@restricted_integral_zero_extension_iff R X mu mm D _ _ md).2
    hi))=> x t.
by rewrite real_total_integrand_graph.
Qed.

(** Source for [aer_mean_height_average]: blueprint in:finish,
    eq:in:selectedenergy and eq:in:highermoment. The integral of
    the test in the mean value inequality is initially extended
    real valued. *)
Lemma aer_mean_height_average (f z : X -> R) (a : \bar R) (H B C : R) :
  0 <= H -> (mu D <= C%:E)%E -> int (fun x => (z x)^+2) B ->
  is_measure_integral mu (real_total_integrand f) a ->
  (forall x, D x -> f x <= 2*((z x)^+2+H)) ->
  (forall x, ~ D x -> f x = 0) ->
  (a <= (2*(B+H*C))%:E)%E.
Proof.
move=> hp mass second fi on off.
have fin : mu D \is a fin_num.
  rewrite ge0_fin_numE; last exact (measure_nonnegative mm _).
  exact (le_lt_trans mass (ltry _)).
have le : fine (mu D) <= C by rewrite -lee_fin (fineK fin).
have mn := measure_restrict_is_measure mm D.
have major := real_total_integral_scale mn 2
  (real_total_integral_add mn second (aer_restricted_constant hp fin)).
have high := (@restricted_integral_zero_extension_iff R X mu mm D _ _ md).1 major.
have upper : ((2*(B+H*fine (mu D)))%:E <= (2*(B+H*C))%:E)%E.
  by rewrite lee_fin ler_wpM2l ?ler0n // lerD2l ler_wpM2l.
apply: (le_trans _ upper).
apply: (@measure_integral_monotone R X mu mm _ _ _ _ fi high).
apply: (measure_almost_everywhere_mono mm _ (measure_almost_everywhere_true mm))=> x _.
case: (pselect (D x))=> dx.
- exists (f x)%:E, (2*((z x)^+2+H))%:E; split; first by apply/real_total_integrand_graph.
  split; last by rewrite lee_fin on.
  apply/partial_function_zero_extension_graph; left; split=> //.
  by apply/real_total_integrand_graph.
exists (f x)%:E, 0%E; split; first by apply/real_total_integrand_graph.
split; last by rewrite (off x dx) lexx.
by apply/partial_function_zero_extension_graph; right.
Qed.

End MeanHeightAverage.
