(** Federer (1969), 4.2.26, p. 431, deformation modulo nu.
    The weighted upper integral under a translated cubical weight
    is the actual nonnegative integral and has the average of
    4.2.7(1), with the original value at weight zero. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic
  PartialExtendedOrderLoci PartialZeroExtension MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralBounds
  MeasurableFunctionUP MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  MeasureNonnegativeIntegral MeasureSubsetIntegral MeasureFiniteUpperApproximant
  RadonMeasureUP EuclideanLebesgueDimensions EuclideanAdditiveGroup
  ParameterizedIntegral CubicalRetraction CubicalRetractionSymmetry
  CubicalRetractionIntegralWeight
  CubicalRetractionIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuDeformationTranslationIntegral.
Variable R : realType.
Variable n : nat.
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation A := (@cubical_unit_cube R n).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation f := (@cubical_weight_power R n).
Local Notation weight d a := (partial_function_total (fun w : E => f d (a+w))).

(** Source for [nu_deformation_weighted_integral]: the translated
    upper integral of Federer 4.2.7, p. 404, to be applied in the
    deformation of chains modulo nu, 4.2.26, p. 431. Use the
    original nonnegative cubical weight in every degree. *)
Definition nu_deformation_weighted_integral (rho : set E -> \bar R)
    d (a : E) : \bar R := measure_upper_integral rho (weight d a).
Local Notation I := nu_deformation_weighted_integral.

(** Source for [nu_deformation_weighted_integral_laws]: the actual
    upper integral in 4.2.7, p. 404, exists as an integral by
    nonnegativity and measurability, as used in 4.2.26, p. 431. *)
Lemma nu_deformation_weighted_integral_laws (rho : set E -> \bar R) d a :
  is_measure rho -> is_radon_measure rho ->
  is_measure_integral rho (weight d a) (I rho d a) /\ (0 <= I rho d a)%E.
Proof.
move=> hm hr.
have hMeas : is_measure_measurable_function rho (weight d a).
  apply: (cubical_weight_power_measurable hm
    (phi := euclidean_translation a) d).
    exact: radon_open_measurable hr.
  exact: euclidean_translation_continuous.
have hAE : measure_almost_everywhere rho
    (partial_extended_nonnegative_locus (weight d a)).
  apply: (measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_true hm)).
  move=> w _; exists (f d (a + w)); split=> //.
  exact: cubical_weight_power_ge0.
have [hI hNonnegative] := nonnegative_measurable_function_integral hm hMeas hAE.
have e := measure_upper_integral_unique
  (measure_upper_integral_specification rho (weight d a)) hI.2.1.
by rewrite /I e.
Qed.

(** Source for [nu_deformation_weighted_integral_average]: the
    original 4.2.7(1), p. 404, written with the total function of
    translated upper integrals. This presentation allows 2.4.8
    for summable errors in the deformation modulo nu, p. 431. *)
Lemma nu_deformation_weighted_integral_average (rho : set E -> \bar R) d :
  is_measure rho -> is_radon_measure rho -> (d <= n)%N ->
  is_measure_subset_integral Leb A (partial_function_total (I rho d))
    ('C(n, d)%:R%:E * rho setT * Leb A)%E.
Proof.
move=> hm hr hd.
apply: (measure_integral_graph_equivalent _ (federer_4_2_7_1 hm hr hd))
  => a v.
rewrite !partial_function_zero_extension_graph /=.
have hI := (nu_deformation_weighted_integral_laws d a hm hr).1.
split=> [[[ha /parameterized_integral_specification h]|h]|[[ha h]|h]];
  [left; split=> //|by right|left; split=> //|by right].
  exact: (measure_integral_unique hI h).
by apply/parameterized_integral_specification; rewrite -h.
Qed.

(** Source for [nu_deformation_weighted_integral_null]: the vanishing
    on the translated zero-weight set follows from a finite upper
    integral, by 2.4.3(4), p. 82, as in 4.2.9, p. 406, and its
    modulo-nu extension in 4.2.26, p. 431. *)
Lemma nu_deformation_weighted_integral_null (rho : set E -> \bar R) d a :
  is_measure rho -> (I rho d a < +oo)%E ->
  rho [set w | u d (w + a) = 0] = 0%E.
Proof.
move=> hm hFin.
have hAE := finite_upper_integral_below_infinity_almost hm hFin.
apply: (measure_null_subset hm _ hAE) => w hw [v [hv hvFin]].
have e : f d (a + w) = +oo%E.
  by rewrite /cubical_weight_power [a + w]addrC /= hw eqxx.
by move: hvFin; rewrite -(hv : f d (a + w) = v) e ltxx.
Qed.
End NuDeformationTranslationIntegral.
