(** Kolasiński, Theorem 1.1. Theorem 10.8 supplies the
    finite-order covers and Corollary 10.14 supplies the
    smooth cover of the support. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric MetricSubsetBackground
  MeasureSupport FiniteInnerSmoothSubmanifoldUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardCompactnessStatement AllardLocalVarifolds
  AllardLocalFirstVariation.
From MK2 Require Import SupportRectifiability FiniteSupportRectifiability SmoothSupportRectifiability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MainTheorem.
Variables (R : realType) (n m : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable U : set X.
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation S := (measure_support (local_varifold_weight V) `&` U).

Theorem mk2_1_1 :
  (m <= n)%N -> open U -> is_local_integral_varifold V ->
  @allard_local_total_first_variation R n m U V U = 0%E ->
  (forall k (alpha : R), (0 < k)%N -> 0 < alpha < 1 ->
    @mk2_has_countable_manifold_cover R n m (fun B => @mk2_is_holder_submanifold R n m B k alpha) S) /\
  @mk2_has_countable_manifold_cover R n m (@is_euclidean_smooth_submanifold R n m) S.
Proof.
move=> dim open_U integral_V stationary.
split.
- move=> k alpha k0 alpha_range.
  have [C [countable_C [class_C [covers_S _]]]] :=
    @mk2_10_8_stationary_integral_finite_rectifiability R n m dim U V open_U integral_V stationary
      k alpha k0 alpha_range.
  by exists C; split; [exact countable_C|split].
have [C [countable_C [smooth_C [covers_S _]]]] :=
  @mk2_10_14_stationary_integral_smooth_rectifiability R n m dim U V open_U integral_V stationary.
by exists C; split; [exact countable_C|split].
Qed.

End MainTheorem.
