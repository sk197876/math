(** Federer (1969), 5.2.3, p. 535: the Borel kernels
    on the product of the centre and point spaces meet
    the countable measurability requirement of Fubini. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import EuclideanInnerProduct InnerMetric EuclideanLebesgueHaar
  EuclideanLebesgueDimensions
  BorelRegularMeasureUP BorelFunctionUP BorelFunctionBasic CountableBorelProduct
  CountablyMeasurableUP CountablyMeasurableFunctions LebesgueProductIntegrands
  RealMetricBackground ExtendedRealOrderTopology ProductMeasure
  PartialFunctionBasic PartialFunctionPreimages MeasurableGraphEquivalence
  MeasureUP MeasureAlmostBasic MeasurableFunctionUP MeasurableRealEmbedding
  SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [elliptic_borel_product_integrand]: the
    Fubini step of Federer 5.2.3, p. 535, uses 2.6.2(4)
    on products of the original Euclidean Lebesgue measures. *)
Theorem elliptic_borel_product_integrand (R : realType) m
    (g : let T := inner_metric_space (@euclidean_inner_productP R m) in
      (T * T)%type -> real_line_metric R) :
  is_borel_function g ->
  let hm := euclidean_lebesgue_is_measure R m in
  is_countably_measure_measurable_function (product_measure hm hm)
    (0%E : extended_real_line R) (real_total_integrand g).
Proof.
move=> hG hm.
pose T := inner_metric_space (@euclidean_inner_productP R m).
pose mu := @euclidean_lebesgue_measure R m.
pose nu := product_measure hm hm.
pose hn := product_measure_is_measure hm hm.
have hBase := euclidean_countable_open_base R m.
have hB := euclidean_lebesgue_borel_regular R m.
have hCount := euclidean_lebesgue_countably_measurable R m.
have [_ [hRegular hWhole]] := @countable_borel_product_background R T T
  mu mu hm hm hBase hBase hB hB hCount hCount.
have hMeas : is_measure_measurable_function nu (partial_function_total g).
  constructor.
  - rewrite partial_function_total_domain; exact: measure_almost_everywhere_true hn.
  - move=> W hW; rewrite partial_function_total_preimage.
    exact: (borel_regular_borel_measurable hn hRegular (hG W hW)).
have hEmbed := measurable_total_real_embedding hn hMeas.
have hI : is_measure_measurable_function nu (real_total_integrand g).
  apply: (measurable_function_graph_equivalent _ hEmbed)=> x z.
  by rewrite real_total_integrand_graph.
exact: (@countably_measurable_function_on_countable_source
  R [the choiceType of (T*T)%type] (extended_real_line R) nu hn 0%E
  (real_total_integrand g) (@extended_real_zero_closed R) hWhole hI).
Qed.
