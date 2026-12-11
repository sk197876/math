(** Federer (1969), 4.2.26, pp. 430–431. The original variation
    of a rectifiable current has a natural multiplicity density
    on a finite Hausdorff carrier, including counting measure in
    degree zero. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology finmap.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  NormMetric InnerNorm InnerMetric NormDifferentialUP HilbertFormCompactness
  CurrentSpaces CurrentCoefficientNorms CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentCompactOpenAmbientVariation RectifiableCurrentBasic
  IntegralCurrentClassesUP AdmissibleDeformationRectifiableRestriction
  RadonBorelRegularity
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureDensity
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureCharacteristicIntegral MeasureSubsetIntegral
  RealSubsetIntegralGraph SummableRealFunctionUP SummableRealArithmetic
  CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure HausdorffCountingMeasure CountingMeasure
  FiniteZeroHausdorffPointData MetricDensities PartialFunctionUP
  NuRepresentativeMetricDensity NuRepresentativeZeroDecomposition
  NuRepresentativeZeroPoints NuRepresentativeZeroMetricDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [nu_zero_counting_density_at_point]: the weight
    of a singleton for a counting density in Federer 2.4.10,
    p. 85 and 2.10.2(1), p. 171, supporting 4.2.26, p. 431. *)
Local Lemma nu_zero_counting_density_at_point
    (R : realType) (X : metricType R) (k : X -> R) (x : X) :
  let H := @hausdorff_measure R X 0%N in
  measure_with_density H (real_total_integrand k) [set x] = (k x)%:E.
Proof.
move=> H.
have hH := @hausdorff_measure_is_measure R X 0%N.
pose s := @CharacteristicFunction.value R X [set x].
have hs := @CharacteristicFunction.laws R X [set x].
have hMeas := @hausdorff_zero_every_set_measurable R X [set x].
have hI := @measure_characteristic_integral R X H hH [set x] s hs hMeas.
have eH : H [set x] = 1%E := @hausdorff_zero_singleton R X x.
rewrite eH in hI.
have hScaled := @real_total_integral_scale R X H hH s 1 (k x) hI.
rewrite mulr1 in hScaled.
have hOn y : [set x] y -> k x * s y = k y.
  move=> ->; by rewrite /s (characteristic_on_set hs erefl) mulr1.
have hOff y : ~ [set x] y -> k x * s y = 0.
  by move=> hy; rewrite /s (characteristic_off_set hs hy) mulr0.
have hSubset := (@real_subset_integral_total R X H [set x] k
  (fun y => k x * s y) (k x)%:E hOn hOff).2 hScaled.
rewrite measure_with_density_laws /measure_subset_upper_integral.
exact: measure_upper_integral_unique
  (measure_upper_integral_specification _ _) hSubset.2.1.
Qed.

(** Source for [nu_rectifiable_zero_integer_amplitude]: the
    degree-zero specialization of the integer variation density
    used in Federer 4.2.26, p. 431. *)
Local Lemma nu_rectifiable_zero_integer_amplitude (R : realType)
    (h2 : (1 + 1 : R) != 0) n
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (T : @current_space R h2 n U hU 0%N)
    (hT : @is_integration_representable_current R h2 n 0%N U hU T) :
  let XT := real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n)) in
  let H := @hausdorff_measure R (inner_metric_space
    (@euclidean_inner_productP R n)) 0%N in
  let G := @CurrentOpenAmbientVariation.value R h2 n 0%N U hU T hT in
  @is_rectifiable_current R h2 n U hU 0%N T ->
  exists B : set (R_n R n), exists k : R_n R n -> nat,
    (H B < +oo)%E /\ (forall x, ~ B x -> k x = 0%N) /\
    G = measure_with_density H (real_total_integrand (fun x => (k x)%:R)) /\
    measure_almost_everywhere H [set x |
      partial_function_graph (@metric_density R XT 0%N G) x ((k x)%:R)%:E].
Proof.
move=> XT H G hRect.
pose X := R_n R n.
pose IT := inner_metric_space (@euclidean_inner_productP R n).
have [K [F [z [hFK hSum]]]] :=
  @nu_rectifiable_zero_point_coefficients R h2 n U hU T hRect.
pose B := [set` F].
pose k (x : X) := if x \in F then absz (z x) else 0%N.
have hB : (H B < +oo)%E.
  change (@hausdorff_measure R IT 0%N B < +oo)%E.
  by rewrite hausdorff_zero_counting_measure /B counting_measure_finite ltry.
have hOff x : ~ B x -> k x = 0%N.
  by rewrite /k; case: ifP => // hx hNot; case: (hNot hx).
have hNormEq : (fun x => @current_vector_mass R h2 n 0%N
    (@nu_zero_point_density R n F z x)) = (fun x => (k x)%:R).
  apply: funext => x.
  rewrite (@nu_zero_point_norm R h2 n F z x) /k.
  by case: ifP => // _; rewrite -intr_norm -natr_absz.
have hEq : G = measure_with_density H
    (real_total_integrand (fun x => (k x)%:R)).
  rewrite -hNormEq /G.
  clear G.
  move: hT; rewrite hSum => hOut.
  exact: (@nu_zero_point_sum_variation R h2 n U hU K F hFK z hOut).
have hG := @current_open_ambient_variation_measure R h2 n 0%N U hU T hT.
have hComp := rectifiable_current_compact_support hRect.
have hReg := radon_borel_regular hG
  (@current_compact_open_ambient_variation_radon R h2 n 0%N U hU T hT hComp).
have hFinite : (G setT < +oo)%E.
  have [L hL] := hRect.
  rewrite /G current_open_ambient_variation_total.
  exact: rectifiable_current_finite_mass hL.
have hAtom := @nu_zero_metric_density_atom R XT G hG hReg hFinite.
have hH := @hausdorff_measure_is_measure R IT 0%N.
exists B,k; split; first exact hB.
split; first exact hOff.
split; first exact hEq.
apply: (measure_almost_everywhere_mono hH _
  (measure_almost_everywhere_true hH)) => x _.
have e : G [set x] = ((k x)%:R)%:E.
  rewrite hEq; exact: (@nu_zero_counting_density_at_point R IT _ x).
change (partial_function_graph (@metric_density R XT 0%N G)
  x ((k x)%:R)%:E).
rewrite -e; exact: hAtom.
Qed.

(** Source for [nu_rectifiable_integer_amplitude]: integer
    amplitudes of the actual variation measure and its actual
    metric density in Federer 4.2.26, pp. 430–431, with the
    finite carrier from 4.1.28, pp. 385–386, or counting measure. *)
Theorem nu_rectifiable_integer_amplitude (R : realType)
    (h2 : (1 + 1 : R) != 0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (T : @current_space R h2 n U hU m)
    (hT : @is_integration_representable_current R h2 n m U hU T) :
  let XT := real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n)) in
  let H := @hausdorff_measure R (inner_metric_space
    (@euclidean_inner_productP R n)) m in
  let G := @CurrentOpenAmbientVariation.value R h2 n m U hU T hT in
  @is_rectifiable_current R h2 n U hU m T ->
  exists K : set (R_n R n), exists k : R_n R n -> nat,
    (H K < +oo)%E /\ (forall x, ~ K x -> k x = 0%N) /\
    G = measure_with_density H (real_total_integrand (fun x => (k x)%:R)) /\
    measure_almost_everywhere H [set x |
      partial_function_graph (@metric_density R XT m G) x ((k x)%:R)%:E].
Proof.
case: m T hT => [|m] T hT.
- exact: (@nu_rectifiable_zero_integer_amplitude R h2 n U hU T hT).
move=> XT H G hRect.
have [K [k [hK [_ [hOff [hVar hAt]]]]]] :=
  @nu_rectifiable_positive_integer_amplitude R h2 n m.+1 U hU
    (ltn0Sn m) T hT hRect.
exists K,k; by split; [exact hK|split; [exact hOff|split]].
Qed.
