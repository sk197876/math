(** Federer (1969), 4.2.25, p. 423. The fixed unit band of an
    integer level current has length one. Split the signed and mass
    coarea integrals into this band and its complement by 2.4.10. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology num_normedtype.
From Federer Require Import RealMetricBackground LebesgueScalarMeasure
  EuclideanLebesgueBoxes MeasureUP MeasureBasic MeasureIntegralUP
  MeasureIntegralSplitting MeasureIntegralGraphEquivalence MeasureSubsetIntegral
  MeasureSubsetConstantIntegral MeasureExtendedCharacteristicIntegral
  ExtendedRealOrderTopology ExtendedRealPartial PartialFunctionUP
  PartialFunctionBasic PartialZeroExtension CharacteristicFunctionUP
  CharacteristicFunctionSealed SummableRealFunctionUP SummableRealArithmetic
  SlicePropertiesFlatSummable.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IndecomposableTopUnitInterval.
Variable R : realType.
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation hLeb := (lebesgue_scalar_is_measure R).
Local Notation I := (`] (0 : R), 1 [ : set (real_line_metric R)).
Local Notation ER := (extended_real_line R).
Local Notation inside f := (partial_function_zero_extension (0 : ER) I f).
Local Notation outside f := (partial_function_zero_extension (0 : ER) (~` I) f).

(** Source for [indecomposable_unit_interval_measure]: the interval
    of integer levels used in Federer 4.2.25, p. 423, has length one
    by 2.5.17, p. 111, and the interval computation of 2.7.16, p. 134. *)
Lemma indecomposable_unit_interval_measure : Leb I = (1 : R)%:E.
Proof. by rewrite (@lebesgue_scalar_open_interval R 0 1 ler01) subr0. Qed.

(** Source for [indecomposable_unit_interval_split_finite]: split a
    finite signed or unsigned coarea integral into the first integer
    band and its complement in Federer 4.2.25, p. 423, using the
    exact measurable splitting of 2.4.10, p. 85. *)
Lemma indecomposable_unit_interval_split_finite (g : partial_function R ER)
    (a : R) :
  is_measure_integral Leb g a%:E ->
  exists b c : R, is_measure_integral Leb (inside g) b%:E /\
    is_measure_integral Leb (outside g) c%:E /\ a = b + c.
Proof.
move=> hI.
have [b [c [hIn [hOut hSum]]]] :=
  (@measure_integral_measurable_split R R Leb hLeb I g a%:E
    (@lebesgue_scalar_open_interval_measurable R 0 1)).1 hI.
have hValues : exists u v : R, b = u%:E /\ c = v%:E /\ a = u + v.
  clear hIn hOut.
  move: hSum; case: b => [b| |]; case: c => [c| |];
    rewrite /extended_add /adde_def /= ?eqxx //.
  by move=> [<-]; exists b, c.
have [u [v [hB [hC hA]]]] := hValues.
rewrite hB in hIn; rewrite hC in hOut.
by exists u, v.
Qed.

(** Source for [indecomposable_unit_interval_nonnegative_integral]:
    the coarea mass of a layer current constant on the unit band
    of Federer 4.2.25, p. 423, integrates to that mass. This is the
    constant case of 2.4.10, p. 85, and permits infinite mass. *)
Lemma indecomposable_unit_interval_nonnegative_integral (g : R -> ER)
    (b : \bar R) :
  (0 <= b)%E -> (forall s, I s -> g s = b) ->
  is_measure_integral Leb (inside (partial_function_total g)) b.
Proof.
move=> hb hG.
have hI := @measure_nonnegative_constant_subset_integral R R Leb I b
  hLeb (@lebesgue_scalar_open_interval_measurable R 0 1) hb.
rewrite /is_measure_subset_integral indecomposable_unit_interval_measure
  mule1 in hI.
apply: (measure_integral_graph_equivalent _ hI) => s z.
rewrite !partial_function_zero_extension_graph.
change ((I s /\ b = z) \/ (~ I s /\ z = 0%E) <->
  (I s /\ g s = z) \/ (~ I s /\ z = 0%E)).
case: (pselect (I s)) => hs; first by rewrite (hG s hs).
split.
  move=> [[h _] | h]; last by right.
  by exfalso; exact: hs h.
move=> [[h _] | h]; last by right.
by exfalso; exact: hs h.
Qed.

(** Source for [indecomposable_unit_interval_signed_integral]: the
    signed coarea action of a level current constant on the unit
    band of Federer 4.2.25, p. 423, integrates to that action by
    linearity of the integral and 2.4.10, p. 85. *)
Lemma indecomposable_unit_interval_signed_integral (g : R -> R) (b : R) :
  (forall s, I s -> g s = b) ->
  is_measure_integral Leb (inside (real_total_integrand g)) b%:E.
Proof.
move=> hG.
pose chi := @CharacteristicFunction.value R R I.
have hChi := @CharacteristicFunction.laws R R I.
have hI := @measure_total_characteristic_integral R R Leb hLeb I chi hChi
  (@lebesgue_scalar_open_interval_measurable R 0 1).
rewrite indecomposable_unit_interval_measure -slice_real_total_integrandE in hI.
have hScaled := @real_total_integral_scale R R Leb hLeb chi 1 b hI.
rewrite mulr1 in hScaled.
apply: (measure_integral_graph_equivalent _ hScaled) => s z.
rewrite partial_function_zero_extension_graph !real_total_integrand_graph.
case: (pselect (I s)) => hs.
- have hOn : chi s = 1 := characteristic_on_set hChi hs.
  rewrite hOn mulr1 (hG s hs); split.
    by move=> h; left; split.
  move=> [[_ h] | [hn _]]; first exact: h.
  by exfalso; exact: hn hs.
- have hOff : chi s = 0 := characteristic_off_set hChi hs.
  rewrite hOff mulr0; split.
    move=> h; right; split; first exact: hs.
    exact: esym h.
  move=> [[h _] | [_ h]]; last by symmetry.
  by exfalso; exact: hs h.
Qed.
End IndecomposableTopUnitInterval.
