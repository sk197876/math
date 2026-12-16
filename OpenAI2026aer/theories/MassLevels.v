(** OpenAI (2026), Proposition 7.4, blueprint ce:weights.
    Comparison of the weighted integral with the mass of a level set. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureIntegralUP
  MeasureAlmostUP MeasureAlmostBasic SummableRealFunctionUP
  MeasureIntegralComparison CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureFiniteCharacteristicIntegral PartialExtendedOrderLoci
  RealTotalCharacteristicBounds CardinalProductCounterexample.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MassLevels.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypothesis mm : is_measure mu.
Variable f : X -> R.
Variables (a c M : R) (Y : set X).
Local Notation int := (is_measure_integral mu (real_total_integrand f) a%:E).

(** Source for [aer_mass_upper_level]: blueprint ce:weights,
    eq:ce:height, upper bound. Only the positive set of f has
    to lie in the region on which the mass is estimated. *)
Lemma aer_mass_upper_level :
  0 < c -> int -> measure_almost_everywhere mu [set x | f x <= c] ->
  (forall x, 0 < f x -> Y x) -> (mu Y <= M%:E)%E -> a <= c*M.
Proof.
move=> cp fi upper sub mass.
pose S := [set x | 0 < f x].
pose s := @CharacteristicFunction.value R X S.
have hs := @CharacteristicFunction.laws R X S.
have ms := @real_total_positive_level_measurable R X mu mm f 0 fi.1.
have ci := @measure_positive_characteristic_integral R X mu mm S s c hs ms cp.
have cp' : (0 <= c%:E)%E by rewrite lee_fin ltW.
rewrite -lee_fin EFinM.
apply: (le_trans _ (lee_wpmul2l cp' (le_trans (measure_mono mm sub) mass))).
apply: (measure_integral_monotone mm fi ci).
apply: (measure_almost_everywhere_mono mm _ upper)=> x fx.
exists (f x)%:E,(c*s x)%:E; split; first by apply/real_total_integrand_graph.
split; first by apply/real_total_integrand_graph.
rewrite lee_fin; case: (pselect (S x))=> sx.
- by rewrite /s (characteristic_on_set hs sx) mulr1.
by rewrite /s (characteristic_off_set hs sx) mulr0 leNgt; apply/negP.
Qed.

(** Source for [aer_mass_lower_level]: blueprint ce:weights,
    eq:ce:payingheight to eq:ce:height. Use a strict lower level
    on the separated mass. The set Y may be nonmeasurable. *)
Lemma aer_mass_lower_level :
  0 < c -> int -> (forall x, 0 <= f x) -> (forall x, Y x -> c < f x) ->
  (M%:E <= mu Y)%E -> c*M <= a.
Proof.
move=> cp fi pos high mass.
pose S := [set x | c < f x].
have ms := @real_total_positive_level_measurable R X mu mm f c fi.1.
have low := @real_total_integral_level_lower_bound R X mu mm S f _ c ms cp fi
  pos (fun x hx => ltW hx).
have cp' : (0 <= c%:E)%E by rewrite lee_fin ltW.
rewrite -lee_fin EFinM.
exact (le_trans (lee_wpmul2l cp' (le_trans mass (measure_mono mm high))) low).
Qed.

End MassLevels.
