(** Kolasiński, Lemma 9.15. The sum of the sheet weights
    integrates the number of sheets through each point. The
    formula keeps the multiplicities of overlapping sheets. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality reals ereal topology.
From Federer Require Import ExtendedRealOrderTopology MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP
  MeasureIntegralGraphEquivalence MeasureIntegralUniqueness MeasureIntegralBounds
  MeasureExtendedCharacteristicIntegral CharacteristicFunctionUP
  CharacteristicFunctionSealed PartialFunctionUP PartialFunctionBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureUpperIntegralMonotone MeasureUpperAlmostEquality
  PartialExtendedOrderLoci MeasureSubsetIntegral
  MeasureDensity RestrictedUpperIntegral NonnegativeSum NonnegativeSumRestriction NonnegativeSumSupport CountingMeasure
  NumericalSum PartialNumericalSumUP MeasureCountableNonnegativeSum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySheetMultiplicityIntegral.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Variables (J : countType) (N : J -> set X) (A : set X).
Local Notation measure_A := (measure_restrict mu A).
Local Notation multiplicity x := (@counting_measure R J [set i | N i x]).

Theorem mk2_9_15_sheet_multiplicity_integral :
  is_measure mu -> (forall i, measure_measurable mu (N i)) ->
  is_measure_integral measure_A (partial_function_total (fun x => multiplicity x))
    (nonnegative_sum setT (fun i => mu (A `&` N i))).
Proof.
move=> is_mu measured.
have is_A := measure_restrict_is_measure is_mu A.
pose chi i := @CharacteristicFunction.value R X (N i).
have chi_laws i := @CharacteristicFunction.laws R X (N i).
have nonnegative i x : (0 <= (chi i x)%:E)%E := @characteristic_extended_nonnegative R X (N i) (chi i) (chi_laws i) x.
have term i : is_measure_integral measure_A (partial_function_total (fun x => (chi i x)%:E)) (mu (A `&` N i)).
  exact: (@measure_total_characteristic_integral R X measure_A is_A (N i) (chi i) (chi_laws i)
    (@measure_restrict_measurable R X mu A (N i) (measured i))).
have series : is_measure_integral measure_A
    (partial_function_total (fun x => nonnegative_sum setT (fun i => (chi i x)%:E)))
    (nonnegative_sum setT (fun i => mu (A `&` N i))).
  refine (@measure_countable_nonnegative_integral_values R X J measure_A is_A setT
    (fun i => partial_function_total (fun x => (chi i x)%:E)) _ _ (countableP _) _ _ _).
  - move=> x z; split.
    + move=> value; exists (fun i => (chi i x)%:E); split; first by move=> i _.
      by rewrite (numerical_sum_nonnegative (fun i _ => nonnegative i x))
        (value : nonnegative_sum setT (fun i => (chi i x)%:E) = z).
    move=> [v [items value]].
    have v0 i : setT i -> (0 <= v i)%E.
      by move=> hi; rewrite -(items i hi : (chi i x)%:E = v i); exact: nonnegative.
    rewrite (numerical_sum_nonnegative v0) in value; case: value=> <-.
    apply: nonnegative_sum_ext=> i hi.
    exact: items i hi.
  - move=> i _ x y <-; exact: nonnegative.
  by move=> i _; exact: term.
apply: (@measure_integral_graph_equivalent R X measure_A _ _ _ _ series)=> x a.
change (nonnegative_sum setT (fun i => (chi i x)%:E) = a <-> multiplicity x = a).
have values : nonnegative_sum setT (fun i => (chi i x)%:E) = multiplicity x.
  have domain : setT `&` [set i | N i x] = [set i | N i x] by rewrite setTI.
  rewrite counting_measure_sum -domain -nonnegative_sum_restrict.
  apply: nonnegative_sum_ext=> i _.
  case: (pselect (N i x))=> Ni.
  - have indexed : [set j | N j x] i := Ni.
    by rewrite /chi (mem_set indexed) (characteristic_on_set (chi_laws i) Ni).
  have indexed : i \notin [set j | N j x] by apply/negP=> /set_mem Hj; exact: Ni Hj.
  by rewrite /chi (negbTE indexed) (characteristic_off_set (chi_laws i) Ni).
by rewrite values.
Qed.

Theorem mk2_9_15_sheet_multiplicity_dominated
    (theta : partial_function X (extended_real_line R)) :
  is_measure mu -> measure_measurable mu A -> (forall i, measure_measurable mu (N i)) ->
  measure_almost_everywhere mu
    [set x | exists v, partial_function_graph theta x v /\ (multiplicity x <= v)%E] ->
  (nonnegative_sum setT (fun i => mu (A `&` N i)) <= measure_with_density mu theta A)%E.
Proof.
move=> is_mu measured_A measured_N ordered.
have is_A := measure_restrict_is_measure is_mu A.
pose count := partial_function_total (fun x => multiplicity x).
have ae_order : measure_almost_everywhere measure_A (partial_extended_le_locus count theta).
  apply/eqP; rewrite eq_le (measure_nonnegative is_A) andbT /measure_restrict.
  change (mu (~` [set x | exists v, partial_function_graph theta x v /\ (multiplicity x <= v)%E]) = 0%E) in ordered.
  rewrite -[0%E in leRHS]ordered.
  apply: (measure_mono is_mu)=> x [_ fails].
  move=> [v [value cmp]]; apply: fails.
  exists (multiplicity x), v; split; first reflexivity.
  by split.
have integral := mk2_9_15_sheet_multiplicity_integral is_mu measured_N.
have value := measure_upper_integral_unique (measure_upper_integral_specification measure_A count) integral.2.1.
have upper := @measure_upper_integral_monotone R X measure_A is_A count theta ae_order.
rewrite value (restricted_upper_integral_zero_extension is_mu theta measured_A)
  -/(measure_subset_upper_integral mu A theta) -(measure_with_density_laws mu theta A) in upper.
exact upper.
Qed.

Theorem mk2_9_15_sheet_multiplicity_agrees
    (theta : partial_function X (extended_real_line R)) :
  is_measure mu -> measure_measurable mu A -> (forall i, measure_measurable mu (N i)) ->
  measure_almost_everywhere measure_A [set x | partial_function_graph theta x (multiplicity x)] ->
  nonnegative_sum setT (fun i => mu (A `&` N i)) = measure_with_density mu theta A.
Proof.
move=> is_mu measured_A measured_N agrees.
have is_A := measure_restrict_is_measure is_mu A.
pose count := partial_function_total (fun x => multiplicity x).
have equal : measure_almost_equal measure_A count theta.
  apply: (@measure_almost_everywhere_mono R X measure_A is_A _ _ _ agrees)=> x value.
  by exists (multiplicity x); split.
have integral := mk2_9_15_sheet_multiplicity_integral is_mu measured_N.
have value := measure_upper_integral_unique (measure_upper_integral_specification measure_A count) integral.2.1.
have upper := @measure_upper_integral_almost_equal R X measure_A is_A count theta equal.
rewrite value (restricted_upper_integral_zero_extension is_mu theta measured_A)
  -/(measure_subset_upper_integral mu A theta) -(measure_with_density_laws mu theta A) in upper.
exact upper.
Qed.

End DecaySheetMultiplicityIntegral.
