(** Federer (1969), 4.2.26, p. 431. Weighted cut
    integrals on the full Euclidean space use the pushforward
    of the original variation on the open-domain subtype. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import ExtendedRealOrderTopology PartialFunctionUP
  PartialFunctionPrecomposition PartialZeroExtension
  PartialZeroExtensionPrecomposition
  MeasureUP MeasureAlmostUP MeasureIntegralUP MeasureIntegral
  MeasureSubsetIntegral MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureNonnegativeIntegral
  MeasurableFunctionUP MeasurableZeroExtension ZeroExtensionNonnegative
  PartialExtendedOrderLoci
  MeasureIntegralGraphEquivalence MeasurePushforward PushforwardIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [nu_deformation_subset_pushforward_upper_integral]:
    the change of variables of Federer 2.4.18(1), pp. 90–91,
    on a subset as in 2.4.10, p. 85, for the weighted costs
    used in the proof of 4.2.26, p. 431. *)
Lemma nu_deformation_subset_pushforward_upper_integral
    (R : realType) (X Y : choiceType) (mu : set X -> \bar R)
    (hm : is_measure mu) (u : X -> Y)
    (f : partial_function Y (extended_real_line R)) (B : set Y) :
  measure_measurable mu (u @^-1` B) ->
  is_measure_measurable_function mu (partial_function_precompose u f) ->
  measure_almost_everywhere mu
    (partial_extended_nonnegative_locus (partial_function_precompose u f)) ->
  measure_subset_upper_integral (measure_pushforward u mu) B f =
    measure_subset_upper_integral mu (u @^-1` B) (partial_function_precompose
  u f).
Proof.
move=> hB hF hPos.
pose A := u @^-1` B.
pose cut := partial_function_zero_extension (0 : extended_real_line R)
  A (partial_function_precompose u f).
pose Cut := partial_function_zero_extension (0 : extended_real_line R) B f.
have hGraph : forall x z,
    partial_function_graph (partial_function_precompose u Cut) x z <->
    partial_function_graph cut x z.
  exact: partial_zero_extension_precompose_graph.
have hMeas := @measurable_zero_extension R X (extended_real_line R)
  mu hm 0 A (partial_function_precompose u f) hB hF.
have hNonneg := @zero_extension_nonnegative_almost R X mu hm
  A (partial_function_precompose u f) hPos.
have [hI _] := @nonnegative_measurable_function_integral R X mu hm
  cut hMeas hNonneg.
have hI' : is_measure_integral mu (partial_function_precompose u Cut)
    (measure_lower_integral mu cut).
  exact: (measure_integral_graph_equivalent
    (fun x z => iff_sym (hGraph x z)) hI).
have hPush := (@measure_pushforward_integral_iff R X Y mu hm
  u Cut hI'.1 _).1 hI'.
rewrite /measure_subset_upper_integral -/cut -/Cut.
rewrite (measure_upper_integral_unique
  (measure_upper_integral_specification _ _) hPush.2.1).
symmetry; exact: (measure_upper_integral_unique
  (measure_upper_integral_specification _ _) hI.2.1).
Qed.
