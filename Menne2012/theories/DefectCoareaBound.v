(** Menne (2012), proof of 5.7(7), pp. 30–31.
    Bound the Jacobian measure below on the good region.
    Integrate the fibre multiplicity bound with coefficients
    Q on the full region and Q - 1 on the short region. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology lra.
From Federer Require Import MeasureUP MeasureBasic MeasureFiniteClosure
  MeasureDensityUP MeasureIntegralUP MeasureIntegralComparison MeasureAlmostUP MeasureAlmostBasic
  PartialExtendedOrderLoci SummableRealFunctionUP SummableRealArithmetic
  CharacteristicFunctionUP CharacteristicFunctionSealed MeasureCharacteristicIntegral
  NonnegativeDensitySetLowerBound RealFiniteDensityIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DefectCoareaBound.
Variables (R : realType) (X Y : choiceType) (Q : nat).
Local Notation q := (Q%:R : R).
Variables (V : set X -> \bar R) (lambda : set Y -> \bar R).
Hypotheses (measure_V : is_measure V) (measure_lambda : is_measure lambda).
Variables (good bad : set X) (full short : set Y).

Local Lemma fibre_integral_upper (count : Y -> R) (a h l : R) :
  lambda full = h%:E -> lambda short = l%:E ->
  measure_measurable lambda full -> measure_measurable lambda short ->
  is_measure_integral lambda (real_total_integrand count) a%:E ->
  measure_almost_everywhere lambda [set x |
    count x <= q * (@CharacteristicFunction.value R Y full x) +
      (q-1) * (@CharacteristicFunction.value R Y short x)] ->
  a <= q * h + (q-1) * l.
Proof.
move=> mass_full mass_short measurable_full measurable_short integral_count bound_count.
pose chi_full := @CharacteristicFunction.value R Y full.
pose chi_short := @CharacteristicFunction.value R Y short.
have integral_full := @measure_characteristic_integral R Y lambda measure_lambda full chi_full
  (@CharacteristicFunction.laws R Y full) measurable_full.
have integral_short := @measure_characteristic_integral R Y lambda measure_lambda short chi_short
  (@CharacteristicFunction.laws R Y short) measurable_short.
change (is_measure_integral lambda (real_total_integrand chi_full) (lambda full)) in integral_full.
change (is_measure_integral lambda (real_total_integrand chi_short) (lambda short)) in integral_short.
rewrite mass_full in integral_full.
rewrite mass_short in integral_short.
have integrated_bound := real_total_integral_add measure_lambda
  (real_total_integral_scale measure_lambda q integral_full)
  (real_total_integral_scale measure_lambda (q-1) integral_short).
have comparison : measure_almost_everywhere lambda
    (partial_extended_le_locus (real_total_integrand count)
      (real_total_integrand (fun x => q * chi_full x + (q-1) * chi_short x))).
  apply: (measure_almost_everywhere_mono measure_lambda _ bound_count)=> x hx.
  exists (count x)%:E, (q * chi_full x + (q-1) * chi_short x)%:E.
  by rewrite !real_total_integrand_graph lee_fin hx.
have integrated := measure_integral_monotone measure_lambda integral_count integrated_bound comparison.
by move: integrated; rewrite lee_fin.
Qed.

(** The measure comparison on the good region may already
    hold after discarding a varifold-null set of planes. *)
Theorem menne_defect_coarea_upper_from_mass
    (count : Y -> R) (c a b g h l : R) :
  c <= 1 -> c*g <= a -> V bad = b%:E ->
  lambda full = h%:E -> lambda short = l%:E ->
  measure_measurable lambda full -> measure_measurable lambda short ->
  is_measure_integral lambda (real_total_integrand count) a%:E ->
  measure_almost_everywhere lambda [set x |
    count x <= q * (@CharacteristicFunction.value R Y full x) +
      (q-1) * (@CharacteristicFunction.value R Y short x)] ->
  c * (g+b) <= b + q * h + (q-1) * l.
Proof.
move=> c1 lower mass_bad mass_full mass_short measurable_full measurable_short
  integral_count count_bound.
have b_nonnegative : 0 <= b.
  by have nonnegative_bad := measure_nonnegative measure_V bad;
    rewrite mass_bad lee_fin in nonnegative_bad.
have upper := fibre_integral_upper mass_full mass_short measurable_full measurable_short
  integral_count count_bound.
have scaled_bad := ler_wpM2r b_nonnegative c1.
rewrite mul1r in scaled_bad.
rewrite mulrDr; lra.
Qed.

(** The coarea identity identifies the Jacobian mass on good with
    the fibre integral. The good and bad regions are the two
    parts of the cylinder over the chosen base set. *)
Theorem menne_defect_coarea_upper (jacobian : X -> R) (nu : set X -> \bar R)
    (count : Y -> R) (c a b g h l : R) :
  0 < c -> c <= 1 ->
  is_measure_density V (real_total_integrand jacobian) nu ->
  (forall z, 0 <= jacobian z) -> (forall z, good z -> c <= jacobian z) ->
  V good = g%:E -> V bad = b%:E -> nu good = a%:E ->
  lambda full = h%:E -> lambda short = l%:E ->
  measure_measurable lambda full -> measure_measurable lambda short ->
  is_measure_integral lambda (real_total_integrand count) a%:E ->
  measure_almost_everywhere lambda [set x |
    count x <= q * (@CharacteristicFunction.value R Y full x) +
      (q-1) * (@CharacteristicFunction.value R Y short x)] ->
  c * (g+b) <= b + q * h + (q-1) * l.
Proof.
move=> cp c1 nu_density jacobian_nonnegative jacobian_lower
  mass_good mass_bad jacobian_mass mass_full mass_short measurable_full measurable_short
  integral_count count_bound.
have positive_weight z : (0 <= (jacobian z)%:E)%E.
  by rewrite lee_fin jacobian_nonnegative.
have lower_weight z : good z -> (c%:E <= (jacobian z)%:E)%E.
  by move=> hz; rewrite lee_fin jacobian_lower.
have lower := @nonnegative_density_set_lower_bound R X V nu measure_V
  (fun z => (jacobian z)%:E) good c (real_finite_density_total_laws nu_density)
  positive_weight cp lower_weight.
rewrite mass_good jacobian_mass -EFinM lee_fin in lower.
exact: (menne_defect_coarea_upper_from_mass c1 lower mass_bad mass_full mass_short
  measurable_full measurable_short integral_count count_bound).
Qed.

End DefectCoareaBound.
