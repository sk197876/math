(** Federer (1969), 4.3.9 (2)–(3), pp. 445–446: the
    variation of the time product is the measure used in
    both iterated integrals. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP NormRegularity
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanOneCoordinate EuclideanOneNormDifferential CurrentSpaces CurrentDomain
  CurrentCartesianDomain CurrentCartesianDomainMapsSealed CurrentCartesianFiniteMassBound
  CurrentHomotopyUP CurrentHomotopyDomain CurrentHomotopyTimeSegment
  CurrentHomotopyTimeDensity CurrentHomotopyProductOrientation CurrentHomotopyOriginalFubini
  CurrentHomotopyTimePartialIntegral CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentMassSealed CurrentMassBasic OrientedSegmentMass
  MeasureUP MeasureIntegralUP MeasureSubsetIntegral PartialFunctionUP ExtendedRealOrderTopology
  PartialFunctionPrecomposition PartialProductSections ParameterizedIntegral
  LebesgueScalarMeasure RealMetricBackground SliceTimeProducts.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceTimeProductMeasures.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N m : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation A := (@current_homotopy_time_domain R setT).
Local Notation hA := (@current_homotopy_time_domain_open R setT (slice_time_full_interval R)).
Local Notation Time := (@current_homotopy_time_segment R setT (slice_time_full_interval R) h2).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation V := (@current_homotopy_product_domain R N setT U).
Local Notation hV := (@current_cartesian_domain_open R 1 N A U hA hU).
Local Notation UT := (current_domain R N U).
Local Notation CT := (current_domain R N.+1 V).
Local Notation Join := (@CartesianCurrentDomain.join R 1 N A U).
Variable T : @current_space R h2 N U hU m.
Local Notation P := (slice_time_product T).

(** Source for [slice_time_product_finite_mass]: a unit time
    factor preserves finiteness of the product mass in
    Federer 4.3.9 (2), p. 445, by the product mass estimate
    of 4.1.12, p. 369, and the segment formula of 4.1.8, p. 362. *)
Lemma slice_time_product_finite_mass :
  (@CurrentMass.value R h2 N m U hU T < +oo)%E ->
  (@CurrentMass.value R h2 N.+1 m.+1 V hV P < +oo)%E.
Proof.
move=> hFin.
have [b [_ hb]] := @current_finite_mass_value R h2 N m U hU T hFin.
have hTime : @CurrentMass.value R h2 1 1 A hA Time = (1:R)%:E.
  rewrite /current_homotopy_time_segment oriented_segment_current_mass euclidean_one_norm_coordinate.
  by rewrite /euclidean_one_embed !ffunE subr0 normr1.
have hProd := @current_cartesian_finite_mass_bound R h2 1 N 1 m A U hA hU Time T 1 b hTime hb.
exact: (le_lt_trans hProd (ltry _)).
Qed.

Hypothesis hT : @is_integration_representable_current R h2 N m U hU T.
Local Notation muT := (@NormalisedCurrent.measure R h2 N m U hU T hT).

(** Source for [slice_time_iterated_scalar_integrand]: the
    ordering of the two integrations in Federer 4.3.9 (2)–(3),
    pp. 445–446, integrated first against the spatial variation
    and then against scalar Lebesgue measure on [0,1]. *)
Definition slice_time_iterated_scalar_integrand (f : partial_function CT (extended_real_line R)) :=
  @current_homotopy_scalar_time_integrand R setT
    (parameterized_integral muT (partial_product_vertical_section (partial_function_precompose Join f))).

(** Source for [slice_time_product_fubini]: the product
    variation identity of Federer 4.1.8, p. 361, and the
    Fubini identity of 2.6.2(4), pp. 115 and 117, yield the
    integrals on the right of 4.3.9 (2)–(3), pp. 445–446. *)
Lemma slice_time_product_fubini
    (hP : @is_integration_representable_current R h2 N.+1 m.+1 V hV P)
    (f : partial_function CT (extended_real_line R)) a :
  is_measure_integral (@NormalisedCurrent.measure R h2 N.+1 m.+1 V hV P hP) f a ->
  is_measure_subset_integral (@lebesgue_scalar_measure R)
    (`[0,1] : set (real_line_metric R)) (slice_time_iterated_scalar_integrand f) a.
Proof.
rewrite (@current_homotopy_product_variation R h2 N m setT
  (slice_time_full_interval R) U hU T hT hP).
exact: (@current_homotopy_original_fubini R h2 N m setT
  (slice_time_full_interval R) U hU T hT f a).
Qed.
End SliceTimeProductMeasures.
