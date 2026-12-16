(** O'Neil (1963), Lemma 1.4 and Theorem 2.6. Translate the
    inner kernel and bound its integral on a measurable set.
    This is the section bound for the convolution integral. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  EuclideanLebesgueTranslation EuclideanBallVolume InnerMetric EssentialKernelRadialPowerIntegral
  MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP MeasureIntegralBounds MeasureNonnegativeSubsetBound
  RestrictedIntegralIdentity MeasureBijectionIntegralTransport MeasureIntegralGraphEquivalence
  PartialFunctionUP PartialFunctionPrecomposition PartialZeroExtension SummableRealFunctionUP RealTotalCharacteristicBounds RealPower.
From ONeil1963 Require Import EuclideanKernelTruncation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EuclideanKernelSection.
Variables (R : realType) (m : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation measured_Leb := (@euclidean_lebesgue_is_measure R m).
Local Notation near r := (@essential_kernel_ball_power_integrand R m (1-m%:R) r).
Local Notation bound r := (m%:R*euclidean_unit_ball_volume R m*r).

Lemma oneil_2_6_order_one_near_section (U : set E) (y : E) (r : R) :
  (0 < m)%N -> 0 < r -> measure_measurable Leb U ->
  exists d : R, is_measure_integral (measure_restrict Leb U)
    (real_total_integrand (fun x : E => near r (x-y))) d%:E /\ 0 <= d <= bound r.
Proof.
move=> m0 r0 measured_U.
pose F x := near r (x-y).
have F0 x : 0 <= F x.
  by rewrite /F /essential_kernel_ball_power_integrand; case: ifP=> _; [exact: real_power_nonnegative|exact: lexx].
have centred := @oneil_2_6_order_one_kernel_near_integral R m r m0 r0.
have translated := (measure_bijection_integral_iff measured_Leb
  (@euclidean_lebesgue_translation_bijection R m (-y)) _ _).2 centred.
have int_F : is_measure_integral Leb (real_total_integrand F) (bound r)%:E.
  apply: (measure_integral_graph_equivalent _ translated)=> x z.
  change (partial_function_graph (real_total_integrand (near r)) (-y+x) z <->
    partial_function_graph (real_total_integrand F) x z).
  have same : -y+x = x-y by rewrite addrC.
  rewrite same /F; reflexivity.
have [value [value0 upper]] := @nonnegative_zero_extension_integral_bound R E Leb measured_Leb U
  (real_total_integrand F) _ measured_U int_F (@real_total_nonnegative_almost R E Leb measured_Leb F F0).
pose a := measure_lower_integral Leb (partial_function_zero_extension 0%E U (real_total_integrand F)).
have finite_a : a \is a fin_num.
  by rewrite (ge0_fin_numE value0); exact: le_lt_trans upper (ltry _).
exists (fine a); rewrite fineK //.
split.
- exact: ((@restricted_integral_zero_extension_iff R E Leb measured_Leb U _ _ measured_U).2 value).
apply/andP; split.
- by rewrite -lee_fin fineK.
by rewrite -lee_fin fineK.
Qed.

End EuclideanKernelSection.
