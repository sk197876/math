(** Kolasiński, Corollary 10.14. The low and full dimensions
    use the smooth covers in Theorem 10.8. For the other
    dimensions, apply Lemma 10.7 with exponent one half at
    every positive order and use the smooth-cover part of
    Lemma 10.16 on the integral density carrier. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric MetricSubsetBackground
  FiniteInnerSmoothSubmanifoldUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardCompactnessStatement AllardLocalVarifolds
  AllardLocalFirstVariation.
From MK2 Require Import FiniteSupportRectifiability OneDimensionalSupport
  DecayCarrierApproximation SmoothSupportFromDecay.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmoothSupportRectifiability.
Variable R : realType.
Local Notation X n := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB n m := (grassmann_bundle R n m).
Local Notation pi n m := (@grassmann_bundle_point R n m).
Local Notation L n m U := (@metric_subset R (GB n m) (pi n m @^-1` U)).
Local Notation smooth n m := (@is_euclidean_smooth_submanifold R n m).

Lemma mk2_10_14_dimensions m l :
  forall (U : set (X (m+l)%N)) (V : set (L (m+l)%N m U) -> \bar R),
    open U -> is_local_integral_varifold V -> @allard_local_total_first_variation R (m+l)%N m U V U = 0%E ->
    @mk2_support_and_weight_manifold_cover R (m+l)%N m U V (smooth (m+l)%N m).
Proof.
case: m=> [|[|d]].
- move=> U V open_U integral_V _.
  exact: (@mk2_10_8_zero_smooth_cover R (0+l)%N U V open_U integral_V).
- move=> U V open_U integral_V stationary.
  exact: (@mk2_10_8_one_dimensional_straight_arc_cover R (1+l)%N U V open_U integral_V stationary).
case: l=> [|l].
- rewrite addn0=> U V open_U integral_V stationary.
  exact: (@mk2_10_8_full_smooth_cover R d.+2 U V open_U integral_V.1 stationary).
move=> U V open_U integral_V stationary.
have m2 : (2<=d.+2)%N by [].
have half : (0 < (1/2:R) < 1).
  apply/andP; split; first by rewrite divr_gt0 ?ltr0n.
  by rewrite ltr_pdivrMr ?ltr0n // mul1r ltr1n.
apply: (@mk2_10_14_positive_codimension_of_approximate_differentiability R d.+2 l.+1 U V
  m2 (ltn0Sn l) open_U integral_V stationary).
move=> k k0.
exact: (@mk2_10_7_density_carrier_santilli_models R d.+1 l.+1 U V k (1/2)
  m2 (ltn0Sn l) k0 half open_U integral_V stationary).
Qed.

Theorem mk2_10_14_stationary_integral_smooth_rectifiability n m :
  (m <= n)%N -> forall (U : set (X n)) (V : set (L n m U) -> \bar R),
    open U -> is_local_integral_varifold V -> @allard_local_total_first_variation R n m U V U = 0%E ->
    @mk2_support_and_weight_manifold_cover R n m U V (smooth n m).
Proof.
move=> dim.
have codimension : exists l, n=(m+l)%N by exists (n-m)%N; rewrite subnKC.
clear dim.
by case: codimension=> l ->; exact: (@mk2_10_14_dimensions m l).
Qed.

End SmoothSupportRectifiability.
