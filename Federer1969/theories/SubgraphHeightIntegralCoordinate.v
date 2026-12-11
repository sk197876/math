(** Federer (1969), 4.5.9 (13), p. 489. The height slice uses
    the one-dimensional Euclidean coordinate space of 4.3.1.
    Its integral equals the scalar Lebesgue integral in (13). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealMetricBackground InnerMetric EuclideanScalarCoordinateMaps
  EuclideanLebesgueDimensions LebesgueScalarMeasure EuclideanOneCoordinate
  ScalarEuclideanApproximateLimits ExtendedRealOrderTopology
  PartialFunctionBasic PartialFunctionPrecomposition MeasurePushforward
  MeasureIntegralUP MeasureIntegralGraphEquivalence
  InjectivePushforwardIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [subgraph_height_integral_coordinate]: use the
    scalar coordinate of the height space in Federer 4.5.9 (13),
    p. 489. The equality of the integrals follows from 2.4.18 and
    the isometric identification of R with R^1. *)
Lemma subgraph_height_integral_coordinate (R : realType)
    (g : R -> extended_real_line R) (a : \bar R) :
  is_measure_integral (@euclidean_lebesgue_measure R 1)
    (partial_function_total
      (fun y : R_n R 1 => g (y ord0))) a ->
  is_measure_integral (@lebesgue_scalar_measure R) (partial_function_total g) a.
Proof.
move=> hI.
pose L := @lebesgue_scalar_measure R.
pose E := @euclidean_one_embed R.
pose Y := (inner_metric_space (@euclidean_inner_productP R 1)).
have hEq : @euclidean_lebesgue_measure R 1 = measure_pushforward E L.
  apply: funext => A.
  exact: (@euclidean_one_embed_measure_preimage R A).
rewrite hEq in hI.
have hInj : injective E := can_inj (@euclidean_one_embedK R).
have hJ := (@injective_pushforward_integral_iff R R Y L
  (@lebesgue_scalar_is_measure R) E _ hInj a).2 hI.
apply: (measure_integral_graph_equivalent _ hJ) => s z.
rewrite partial_function_precompose_total.
change (g (euclidean_one_project (E s)) = z <-> g s = z).
by rewrite euclidean_one_embedK.
Qed.
