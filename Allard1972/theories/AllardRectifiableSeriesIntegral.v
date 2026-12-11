(** Allard (1972), proof of 3.5(3), pp. 432–433.
    Integrate a nonnegative measurable function against the
    defining series of a rectifiable varifold. Federer's
    characteristic expansion gives the same level sets for
    the series measure and each summand, and the two
    nonnegative sums can then be interchanged. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic
  MeasureUP MeasureBasic MeasurableFunctionUP MeasureIntegralUP MeasureIntegralUniqueness
  WeightedCharacteristicExpansionUP GreedyCharacteristicSystemSealed GreedySystemRepresentation
  WeightedCharacteristicIntegral PositiveVanishingWeightsSealed
  NonnegativeSum NonnegativeSumScale NonnegativeSumProduct NonnegativeSumSupport.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section RectifiableSeriesIntegral.
Variables (R : realType) (X : choiceType).
Variables (mu : set X -> \bar R) (mu_ : nat -> set X -> \bar R) (c : nat -> R).
Variable f : X -> extended_real_line R.
Local Notation F := (partial_function_total f).

Theorem allard_rectifiable_series_integral (a : nat -> \bar R) :
  is_measure mu -> (forall i, is_measure (mu_ i)) -> (forall i, (0 <= c i)%R) ->
  (forall B, mu B = nonnegative_sum [set: nat] (fun i => (c i)%:E * mu_ i B)) ->
  is_measure_measurable_function mu F -> (forall x, 0 <= f x) ->
  (forall i, is_measure_integral (mu_ i) F (a i)) ->
  is_measure_integral mu F (nonnegative_sum [set: nat] (fun i => (c i)%:E * a i)).
Proof.
move=> measure_mu measure_mu_ c0 series meas_f f0 has_integral.
pose r := @PositiveVanishingWeights.value R.
have r_laws := @PositiveVanishingWeights.laws R.
have positive_r := expansion_weights_positive r_laws.
pose system := @GreedyCharacteristicSystem.value R X f r.
pose A := system.1.
pose s := system.2.
have laws := @GreedyCharacteristicSystem.laws R X f r.
have expands nu : is_measure nu -> is_measure_measurable_function nu F ->
    is_weighted_characteristic_expansion nu f r A s.
  move=> measure_nu meas_nu.
  exact: (@greedy_system_weighted_representation R X nu measure_nu f r A s meas_nu f0 r_laws laws).
have source := @weighted_characteristic_expansion_integral R X mu measure_mu f r A s
  positive_r (expands _ measure_mu meas_f).
have component i : a i = nonnegative_sum setT (fun j => (r j)%:E * mu_ i (A j)).
  apply: measure_integral_unique (has_integral i) _.
  exact: (@weighted_characteristic_expansion_integral R X (mu_ i) (measure_mu_ i) f r A s
    positive_r (expands _ (measure_mu_ i) (has_integral i).1)).
pose term (p : nat * nat) := (r p.2)%:E * ((c p.1)%:E * mu_ p.1 (A p.2)).
have nonnegative p : ([set: nat] `*` [set: nat]) p -> 0 <= term p.
  move=> _; rewrite /term; apply: mule_ge0.
  - by rewrite lee_fin ltW //; exact: positive_r.
  - apply: mule_ge0; first by rewrite lee_fin c0.
    exact: (@measure_nonnegative R X (mu_ p.1) (measure_mu_ p.1) (A p.2)).
have reorder : nonnegative_sum [set: nat] (fun j => (r j)%:E * mu (A j)) =
    nonnegative_sum [set: nat] (fun i => (c i)%:E * a i).
  apply: (@eq_trans _ _ (nonnegative_sum ([set: nat] `*` [set: nat]) term) _).
  - rewrite nonnegative_sum_product_second //; apply: nonnegative_sum_ext=> j _.
    rewrite series -nonnegative_sum_scale; first by [].
    + exact: ltW (positive_r j).
    + move=> i _; apply: mule_ge0; first by rewrite lee_fin c0.
      exact: (@measure_nonnegative R X (mu_ i) (measure_mu_ i) (A j)).
  - rewrite nonnegative_sum_product_first //; apply: nonnegative_sum_ext=> i _.
    rewrite component -nonnegative_sum_scale; last 2 first.
    + exact: c0.
    + move=> j _; apply: mule_ge0; first by rewrite lee_fin ltW //; exact: positive_r.
      exact: (@measure_nonnegative R X (mu_ i) (measure_mu_ i) (A j)).
    apply: nonnegative_sum_ext=> j _.
    by rewrite /term /= muleCA.
by rewrite reorder in source.
Qed.

End RectifiableSeriesIntegral.
