(** Kolasiński, Lemma 9.18, eq:decay:first-variation. Sum the
    positive and negative parts of the sheet variation integrals
    and subtract their finite totals. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import MeasureUP MeasureBasic MeasureSum CountablyMeasurableUP
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralBounds MeasureUpperIntegralNonnegative RealTotalCharacteristicBounds
  SummableRealFunctionUP SummableRealArithmetic
  NumericalSum NumericalSumDifference NumericalSumValues NonnegativeSum NonnegativeSumSupport ExtendedRealPartial.
From MK2 Require Import DecaySheetIntegralSum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetSignedIntegralSum.
Variables (R : realType) (X : choiceType) (J : countType) (mu : J -> set X -> \bar R).
Variable f : X -> R.
Local Notation whole := (fun A : set X => nonnegative_sum setT (fun j => mu j A)).
Local Notation pos := (fun x => Num.max (f x) 0).
Local Notation neg := (fun x => Num.max (-f x) 0).
Variables (a p n : J -> R) (P N : R).

Theorem mk2_9_18_sheet_sum_signed_integral :
  (forall j, is_measure (mu j)) ->
  (forall j, measure_countably_measurable (mu j) setT) -> measure_countably_measurable whole setT ->
  (forall j t, measure_measurable (mu j) [set x | t < pos x] /\
    measure_measurable (mu j) [set x | t < neg x]) ->
  (forall j, is_measure_integral (mu j) (real_total_integrand f) (a j)%:E) ->
  (forall j, is_measure_integral (mu j) (real_total_integrand pos) (p j)%:E /\
    is_measure_integral (mu j) (real_total_integrand neg) (n j)%:E) ->
  nonnegative_sum setT (fun j => (p j)%:E) = P%:E ->
  nonnegative_sum setT (fun j => (n j)%:E) = N%:E ->
  numerical_sum setT (fun j => (a j)%:E) = Some (P-N)%:E /\
  is_measure_integral whole (real_total_integrand f) (P-N)%:E.
Proof.
move=> measures count_components count_whole measurable_levels signed parts sum_pos sum_neg.
have sum_W : is_measure_sum setT mu whole by move=> B.
have measure_whole := @measure_sum_is_measure R X J setT mu whole (fun j _ => measures j) sum_W.
have pos0 x : 0 <= pos x by rewrite le_max lexx orbT.
have neg0 x : 0 <= neg x by rewrite le_max lexx orbT.
have difference : (fun x => pos x-neg x) = f.
  apply: funext=> x.
  change (Num.max (f x) 0 - Num.max (-f x) 0 = f x).
  case: (leP 0 (f x))=> sign.
  - have negative : - (f x) <= 0 by rewrite oppr_le0.
    by rewrite (max_r negative) subr0.
  have positive : 0 <= - (f x) by rewrite oppr_ge0 ltW.
  by rewrite (max_l positive) sub0r opprK.
have each j : (a j)%:E = ((p j)%:E-(n j)%:E)%E.
  have I := @real_total_integral_subtract R X (mu j) (measures j) pos neg (p j) (n j) (parts j).1 (parts j).2.
  rewrite difference in I.
  by rewrite -EFinB (measure_integral_unique (signed j) I).
have sign_p j : (0 <= (p j)%:E)%E.
  have h := @measure_upper_integral_nonnegative R X (mu j) (measures j) (real_total_integrand pos)
    (@real_total_nonnegative_almost R X (mu j) (measures j) pos pos0).
  by rewrite (measure_upper_integral_unique (measure_upper_integral_specification _ _) (parts j).1.2.1) in h.
have sign_n j : (0 <= (n j)%:E)%E.
  have h := @measure_upper_integral_nonnegative R X (mu j) (measures j) (real_total_integrand neg)
    (@real_total_nonnegative_almost R X (mu j) (measures j) neg neg0).
  by rewrite (measure_upper_integral_unique (measure_upper_integral_specification _ _) (parts j).2.2.1) in h.
split.
- have same : (fun j => (a j)%:E) = fun j => ((p j)%:E-(n j)%:E)%E := funext each.
  rewrite same numerical_sum_difference; [|by move=> j _|by move=> j _|by rewrite sum_pos sum_neg !ltry].
  by rewrite sum_pos sum_neg /extended_subtract /extended_add /=.
have p_integral := @mk2_9_17_sheet_sum_nonnegative_integral R X J mu pos (fun j => (p j)%:E)
  measures count_components count_whole pos0 (fun j t => (measurable_levels j t).1) (fun j => (parts j).1).
have n_integral := @mk2_9_17_sheet_sum_nonnegative_integral R X J mu neg (fun j => (n j)%:E)
  measures count_components count_whole neg0 (fun j t => (measurable_levels j t).2) (fun j => (parts j).2).
rewrite sum_pos in p_integral; rewrite sum_neg in n_integral.
have I := @real_total_integral_subtract R X whole measure_whole pos neg P N p_integral n_integral.
by rewrite difference in I.
Qed.

End DecaySheetSignedIntegralSum.
