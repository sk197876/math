(** Kolasiński, Lemma 9.18, eq:decay:first-variation. A compact
    continuous test has a finite integral against the sheet sum, and
    that integral equals the numerical sum of its sheet integrals. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import MeasureUP MeasureBasic MeasureFiniteClosure MeasureSplit MeasureSum
  CountablyMeasurableBasic TopologicalBorel MeasureIntegralUP MeasureIntegralUniqueness
  SummableRealFunctionUP CompactSupportFunctionUP CompactSupportSummability FunctionLatticeUP
  RadonCompactIntegralPositiveParts CovariantMeasureOpenMeasurability NonnegativeSum NumericalSum.
From MK2 Require Import DecaySheetIntegralSum DecaySheetSignedIntegralSum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetCompactIntegral.
Variables (R : realType) (X : topologicalType) (J : countType).
Variables (mu : J -> set X -> \bar R) (f : X -> R) (a : J -> R).
Local Notation W := (fun A : set X => nonnegative_sum setT (fun j => mu j A)).
Local Notation pos := (fun x => Num.max (f x) 0).
Local Notation neg := (fun x => Num.max (-f x) 0).

Theorem mk2_9_18_sum_compact_integral :
  (forall j, is_measure (mu j)) ->
  (forall j A, borel_set A -> measure_measurable (mu j) A) ->
  (W setT < +oo)%E -> compactly_supported_continuous_functions f ->
  (forall j, is_measure_integral (mu j) (real_total_integrand f) (a j)%:E) ->
  exists b, numerical_sum setT (fun j => (a j)%:E) = Some b%:E /\
    is_measure_integral W (real_total_integrand f) b%:E.
Proof.
move=> measures borels finite_W test integrals.
have summed : is_measure_sum setT mu W by move=> B.
have measure_W := @measure_sum_is_measure R X J setT mu W (fun j _ => measures j) summed.
have borel_W A (bA : borel_set A) : measure_measurable W A.
  exact: (@measure_sum_measurable R X J setT mu W A (fun j _ => measures j) summed
    (fun j _ => borels j A bA)).
have finite_mu j : (mu j setT < +oo)%E.
  exact: le_lt_trans (nonnegative_sum_term (fun i => mu i setT) (I : setT j)) finite_W.
have count_mu j := finite_measurable_set_countably_measurable
  (measure_measurable_whole (measures j)) (finite_mu j).
have count_W := finite_measurable_set_countably_measurable (measure_measurable_whole measure_W) finite_W.
have [positive [negative _]] := compact_function_positive_parts test.
have summable (nu : set X -> \bar R) : is_measure nu -> (forall A, borel_set A -> measure_measurable nu A) ->
    (nu setT < +oo)%E -> forall u, compactly_supported_continuous_functions u -> summable_real_functions nu u.
  move=> measure_nu borel_nu finite_nu u u_K.
  have finite_K K : compact K -> (nu K < +oo)%E.
    move=> _; exact: le_lt_trans (measure_mono measure_nu (subsetT K)) finite_nu.
  have result := @compactly_supported_summable R X nu measure_nu borel_nu finite_K u u_K.
  exact result.
have [p Hp] := choice (fun j => summable (mu j) (measures j) (borels j) (finite_mu j) pos positive.1).
have [n Hn] := choice (fun j => summable (mu j) (measures j) (borels j) (finite_mu j) neg negative.1).
have [P HP] := summable W measure_W borel_W finite_W pos positive.1.
have [N HN] := summable W measure_W borel_W finite_W neg negative.1.
have P_level j t : measure_measurable (mu j) [set x | t < pos x].
  exact: (borels j _ (open_borel_set (real_strict_upper_level_open t positive.1.1))).
have N_level j t : measure_measurable (mu j) [set x | t < neg x].
  exact: (borels j _ (open_borel_set (real_strict_upper_level_open t negative.1.1))).
have p_sum := @mk2_9_17_sheet_sum_nonnegative_integral R X J mu pos _ measures
  count_mu count_W positive.2 P_level Hp.
have n_sum := @mk2_9_17_sheet_sum_nonnegative_integral R X J mu neg _ measures
  count_mu count_W negative.2 N_level Hn.
have [sum_b I_b] := @mk2_9_18_sheet_sum_signed_integral R X J mu f a p n P N
  measures count_mu count_W (fun j t => conj (P_level j t) (N_level j t)) integrals
  (fun j => conj (Hp j) (Hn j)) (measure_integral_unique p_sum HP) (measure_integral_unique n_sum HN).
by exists (P-N).
Qed.

End DecaySheetCompactIntegral.
