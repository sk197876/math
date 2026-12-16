(** Menne (2012), proof of 5.7(1), p. 30.
    The non-natural-density exception in the base
    lies in the projection of the ambient Hausdorff
    null set from Allard 3.5(1)(c). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import EuclideanInnerProduct InnerMetric HilbertFormCompactness
  NormMetric EuclideanProjectionMetric EuclideanProjectionSpace
  HausdorffMeasure HausdorffRestrictedLipschitz EuclideanHausdorffLebesgue
  EuclideanLebesgueDimensions MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic LipschitzUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries AllardIntegralCarrier.
From Menne2012 Require Import FibreDensityMeasurability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Theorem menne_natural_fibre_exception_null (R : realType) (m n : nat)
    (p : orthogonal_projection_metric_space R n m)
    (V : set (grassmann_bundle R n m) -> \bar R) :
  is_integral_varifold V ->
  euclidean_lebesgue_measure m
    (euclidean_projection_linear p @` (~` @menne_natural_density_locus R
      (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)))
      (varifold_weight V) m)) = 0%E.
Proof.
move=> integral_V.
pose X := inner_metric_space (@euclidean_inner_productP R n).
pose XN := real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)).
pose Y := inner_metric_space (@euclidean_inner_productP R m).
pose A : set X := ~` @menne_natural_density_locus R XN (varifold_weight V) m.
have [C [g [_ _ _ _ [_ density]]]] := allard_integral_carrier_data integral_V.
have measure_X := @hausdorff_measure_is_measure R X m.
have measure_Y := @hausdorff_measure_is_measure R Y m.
have natural_ae : @measure_almost_everywhere R X (@hausdorff_measure R X m)
    (@menne_natural_density_locus R XN (varifold_weight V) m).
  apply: (measure_almost_everywhere_mono measure_X _ density)=> x hx.
  by exists (g x).
have contraction : is_metric_lipschitz_bound setT (euclidean_projection_linear p : X -> Y) 1.
  by split; first exact: ler01; move=> x y _ _; rewrite mul1r; exact: euclidean_projection_nonexpanding.
have bound := @hausdorff_lipschitz_on_bound R X Y setT (euclidean_projection_linear p)
  1 m A contraction (subsetT A).
have ae0 : @hausdorff_measure R X m A = 0%E := natural_ae.
rewrite expr1n ae0 mule0 in bound.
rewrite -(euclidean_hausdorff_spherical_lebesgue _).1.
by apply/eqP; rewrite eq_le (measure_nonnegative measure_Y) andbT.
Qed.
