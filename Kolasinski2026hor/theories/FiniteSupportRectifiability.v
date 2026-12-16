(** Kolasiński, Theorem 10.8. The dimension-zero, straight-line
    and full-dimension cases yield smooth manifolds. In positive
    codimension and dimension at least two, use the fixed-order
    Hölder cover of the integral density carrier. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric MetricSubsetBackground
  MeasureUP MeasureBasic MeasureSupport MeasureAlmostUP MeasureAlmostBasic HausdorffMeasure
  EuclideanSubmanifoldUP FiniteInnerSmoothSubmanifoldUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardCompactnessStatement AllardLocalVarifolds
  AllardLocalWeightRegularity AllardLocalFirstVariation AllardBesicovitchMeasures.
From MK2 Require Import SupportRectifiability ZeroDimensionalSupport OneDimensionalSupport
  FullDimensionalWeightConstancy HolderSupportFromDecay.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FiniteSupportRectifiability.
Variable R : realType.
Local Notation X n := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB n m := (grassmann_bundle R n m).
Local Notation pi n m := (@grassmann_bundle_point R n m).
Local Notation H n m := (@hausdorff_measure R (X n) m).
Local Notation S U V := (measure_support (local_varifold_weight V) `&` U).
Local Notation L n m U := (@metric_subset R (GB n m) (pi n m @^-1` U)).
Local Notation smooth n m := (@is_euclidean_smooth_submanifold R n m).
Local Notation holder n m k alpha := (fun B => @mk2_is_holder_submanifold R n m B k alpha).

Definition mk2_support_and_weight_manifold_cover n m (U : set (X n)) (V : set (L n m U) -> \bar R)
    (class : set (X n) -> Prop) :=
  exists C : set (set (X n)), countable C /\ (forall B, C B -> class B) /\
    measure_almost_included (H n m) (S U V) (\bigcup_(B in C) B) /\
    measure_almost_everywhere (local_varifold_weight V) (\bigcup_(B in C) B).

Lemma mk2_10_8_cover_of_smooth n m (U : set (X n)) (V : set (L n m U) -> \bar R) k (alpha : R) :
  0 < alpha < 1 -> @mk2_support_and_weight_manifold_cover n m U V (smooth n m) ->
  @mk2_support_and_weight_manifold_cover n m U V (holder n m k alpha).
Proof.
move=> /andP[alpha0 alpha1] [C [countable_C [smooth_C [covers carried]]]].
exists C; split; first exact countable_C.
split; last by split.
by move=> B in_C; exact: mk2_smooth_submanifold_is_holder alpha0 (ltW alpha1) (smooth_C B in_C).
Qed.

Lemma mk2_10_8_zero_smooth_cover n (U : set (X n)) (V : set (L n O U) -> \bar R) :
  open U -> is_local_integral_varifold V ->
  @mk2_support_and_weight_manifold_cover n O U V (smooth n O).
Proof.
move=> open_U integral_V.
have [_ [C [countable_C [smooth_C union_C]]]] := mk2_10_8_zero_dimensional_support open_U integral_V.
have is_V := integral_V.1.
have measure_mu := allard_local_weight_is_measure is_V.
have off_support := @allard_support_complement_null R n (local_varifold_weight V) measure_mu.
have off_domain : local_varifold_weight V (~` U)=0%E.
  exact: (@allard_local_weight_null_outside R n O U V _ is_V (fun _ hx => hx)).
exists C; split; first exact countable_C.
split; first exact smooth_C.
rewrite union_C; split.
- by rewrite /measure_almost_included setDv (measure_empty (@hausdorff_measure_is_measure R (X n) O)).
rewrite /measure_almost_everywhere setCI.
exact: (measure_null_union measure_mu off_support off_domain).
Qed.

Lemma mk2_10_8_full_smooth_cover n (U : set (X n)) (V : set (L n n U) -> \bar R) :
  open U -> allard_local_varifold V -> @allard_local_total_first_variation R n n U V U = 0%E ->
  @mk2_support_and_weight_manifold_cover n n U V (smooth n n).
Proof.
move=> open_U is_V stationary.
have [_ smooth_S carried] := mk2_10_8_full_dimensional_support open_U is_V stationary.
exists [set S U V]; split; first exact: finite_set_countable (finite_set1 (S U V)).
split; first by move=> B ->.
have union_S : (\bigcup_(B in [set S U V]) B) = S U V.
  apply/seteqP; split=> x; first by move=> [B ->].
  by move=> Sx; exists (S U V).
rewrite union_S; split; last exact carried.
by rewrite /measure_almost_included setDv (measure_empty (@hausdorff_measure_is_measure R (X n) n)).
Qed.

Lemma mk2_10_8_dimensions m l :
  forall (U : set (X (m+l)%N)) (V : set (L (m+l)%N m U) -> \bar R),
    open U -> is_local_integral_varifold V -> @allard_local_total_first_variation R (m+l)%N m U V U=0%E ->
    forall k (alpha : R), (0 < k)%N -> 0 < alpha < 1 ->
    @mk2_support_and_weight_manifold_cover (m+l)%N m U V (holder (m+l)%N m k alpha).
Proof.
case: m=> [|[|d]].
- move=> U V open_U integral_V _ k alpha _ alpha_range.
  exact: (@mk2_10_8_cover_of_smooth (0+l)%N 0%N U V k alpha alpha_range
    (@mk2_10_8_zero_smooth_cover (0+l)%N U V open_U integral_V)).
- move=> U V open_U integral_V stationary k alpha _ alpha_range.
  exact: (@mk2_10_8_cover_of_smooth (1+l)%N 1%N U V k alpha alpha_range
    (@mk2_10_8_one_dimensional_straight_arc_cover R (1+l)%N U V open_U integral_V stationary)).
case: l=> [|l].
- rewrite addn0=> U V open_U integral_V stationary k alpha _ alpha_range.
  exact: (@mk2_10_8_cover_of_smooth d.+2 d.+2 U V k alpha alpha_range
    (@mk2_10_8_full_smooth_cover d.+2 U V open_U integral_V.1 stationary)).
move=> U V open_U integral_V stationary k alpha k0 alpha_range.
have m2 : (2<=d.+2)%N by [].
exact: (@mk2_10_8_positive_codimension R d.+1 l.+1 U V k alpha
  m2 (ltn0Sn l) k0 alpha_range open_U integral_V stationary).
Qed.

Theorem mk2_10_8_stationary_integral_finite_rectifiability n m :
  (m <= n)%N -> forall (U : set (X n)) (V : set (L n m U) -> \bar R),
    open U -> is_local_integral_varifold V -> @allard_local_total_first_variation R n m U V U=0%E ->
    forall k (alpha : R), (0 < k)%N -> 0 < alpha < 1 ->
    @mk2_support_and_weight_manifold_cover n m U V (holder n m k alpha).
Proof.
move=> dim.
have codimension : exists l, n=(m+l)%N by exists (n-m)%N; rewrite subnKC.
clear dim.
by case: codimension=> l ->; exact: (@mk2_10_8_dimensions m l).
Qed.

Corollary mk2_10_8_stationary_integral_countable_finite_class n m :
  (m <= n)%N -> forall (U : set (X n)) (V : set (L n m U) -> \bar R),
    open U -> is_local_integral_varifold V -> @allard_local_total_first_variation R n m U V U=0%E ->
    forall k, (0 < k)%N -> exists C : set (set (X n)),
      countable C /\ (forall B, C B -> @is_euclidean_submanifold R n m k B) /\
      measure_almost_everywhere (local_varifold_weight V) (\bigcup_(B in C) B).
Proof.
move=> dim U V open_U integral_V stationary k k0.
have half : (0 < (1/2:R) < 1).
  apply/andP; split; first by rewrite divr_gt0 ?ltr0n.
  by rewrite ltr_pdivrMr ?ltr0n // mul1r ltr1n.
have [C [countable_C [classes [_ carries]]]] := @mk2_10_8_stationary_integral_finite_rectifiability
  n m dim U V open_U integral_V stationary k (1/2) k0 half.
exists C; split; first exact countable_C.
split; last exact carries.
move=> B in_C z Bz.
have [T [D [f [g [Z [straightens _]]]]]] := classes B in_C z Bz.
by exists T,D,f,g,Z.
Qed.

End FiniteSupportRectifiability.
