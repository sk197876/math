(** Federer (1969), 4.2.26, p. 431. Weighted error series are
    finite at almost every common cubical translation. Combine
    the exact cubical averages of 4.2.7(1) with the countable
    nonnegative integral sum of 2.4.8. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic
  PartialZeroExtension PartialExtendedOrderLoci PartialNumericalSum
  NonnegativeSum NonnegativeSumScale NumericalSum MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralBounds
  MeasureIntegralUniqueness MeasureFiniteUpperApproximant
  MeasureCountableNonnegativeSum RadonMeasureUP EuclideanLebesgueDimensions
  CubicalRetractionSymmetry CubicalRetractionIntegralSimplex
  NuDeformationTranslationIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuDeformationTranslationSeries.
Variable R : realType.
Variable n : nat.
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation A := (@cubical_unit_cube R n).
Local Notation D := (@setT nat).
Local Notation W := (@nu_deformation_weighted_integral R n).
Local Notation ext := (partial_function_zero_extension
  (0 : extended_real_line R)).

(** Source for [nu_deformation_weighted_series_almost]: the
    almost-everywhere convergence needed for approximation in the
    modulo-nu deformation of Federer 4.2.26, p. 431. For a summable
    family of Radon measures and any degree d <= n, the sum of
    their translated weighted integrals has finite integral on
    the cube, by 4.2.7(1), p. 404, and 2.4.8, p. 84. *)
Lemma nu_deformation_weighted_series_almost d (mu : nat -> set E -> \bar R) :
  (d <= n)%N -> (forall i, is_measure (mu i)) ->
  (forall i, is_radon_measure (mu i)) ->
  (nonnegative_sum D (fun i => mu i setT) < +oo)%E ->
  measure_almost_everywhere_on Leb A
    [set a | (nonnegative_sum D (fun i => W (mu i) d a) < +oo)%E].
Proof.
move=> hd hm hr hSummable.
pose G i := ext A (partial_function_total (W (mu i) d)).
pose c := ('C(n, d)%:R * (2 ^+ n)%:R : R).
pose a i := (c%:E * mu i setT)%E.
have hc : 0 <= c by rewrite /c mulr_ge0 ?ler0n.
have hIntegral i : is_measure_integral Leb (G i) (a i).
  rewrite /a /c EFinM -(@cubical_unit_cube_measure R n).
  rewrite -muleA [(Leb A * _)%E]muleC muleA.
  exact: (nu_deformation_weighted_integral_average (hm i) (hr i) hd).
have hW0 i x : (0 <= W (mu i) d x)%E.
  exact: (@nu_deformation_weighted_integral_laws R n (mu i) d x
    (hm i) (hr i)).2.
have hG0 i x y : partial_function_graph (G i) x y -> (0 <= y)%E.
  rewrite /G partial_function_zero_extension_graph /=.
  by case=> [[_ <-]|[_ ->]]; [exact: hW0|exact: lexx].
pose H := partial_function_numerical_sum D G.
have hH := @measure_countable_nonnegative_integral_values R E nat Leb
  (euclidean_lebesgue_is_measure R n) D G H a (countableP D)
  (partial_function_numerical_sum_laws D G) (fun i _ => hG0 i)
  (fun i _ => hIntegral i).
have hTotal : (nonnegative_sum D a < +oo)%E.
  rewrite /a nonnegative_sum_scale //.
    by apply: lte_mul_pinfty.
  by move=> i _; exact: (measure_nonnegative (hm i) setT).
have eH := measure_upper_integral_unique
  (measure_upper_integral_specification Leb H) hH.2.1.
have hUpper : (measure_upper_integral Leb H < +oo)%E by rewrite eH.
have hae := finite_upper_integral_below_infinity_almost
  (euclidean_lebesgue_is_measure R n) hUpper.
apply/measure_almost_everywhere_on_implication.
apply: (measure_almost_everywhere_mono (euclidean_lebesgue_is_measure R n)
  _ hae) => x [v [hv hvFin]] hx.
have hValue : partial_function_graph H x
    (nonnegative_sum D (fun i => W (mu i) d x)).
  apply/partial_function_numerical_sum_graph.
  exists (fun i => W (mu i) d x); split.
    move=> i _; apply/partial_function_zero_extension_graph.
    by left.
  exact: numerical_sum_nonnegative (fun i _ => hW0 i x).
rewrite -(partial_function_single_valued hValue hv) in hvFin.
exact: hvFin.
Qed.
End NuDeformationTranslationSeries.
