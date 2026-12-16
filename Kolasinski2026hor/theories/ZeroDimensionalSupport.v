(** MK2, Theorem 10.8, the zero-dimensional case.
    Locally the support of an integral zero-varifold is finite.
    Its points give a countable cover by smooth singleton manifolds. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric MetricSubsetBackground
  MeasureUP MeasureBasic MeasureAlmostBasic MeasureIndexedCover RadonMeasureUP MeasureSupportUP MeasureSupport
  NonnegativeSum HausdorffMeasure HausdorffCountingMeasure CountingMeasure
  RectifiableManifoldCoverUP MeasureAlmostUP ZeroSubmanifold FiniteInnerSmoothSubmanifoldUP
  GrassmannSubspaces EuclideanSubmanifoldUP InnerNorm HilbertFormCompactness
  NormOpenDomainLaws NormBallTranslation.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSum AllardRectifiableSeries
  AllardLocalVarifolds AllardLocalWeightRegularity AllardCompactnessStatement
  AllardLocalIntegralCut AllardLocalVarifoldOpenRestriction AllardLocalIntegralDensity AllardBesicovitchMeasures.
From MK2 Require Import SupportRectifiability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ZeroDimensionalSupport.
Variables (R : realType) (n : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n 0).
Local Notation pi := (@grassmann_bundle_point R n 0).
Local Notation H := (@hausdorff_measure R X 0%N).

Lemma mk2_10_8_smooth_singleton (a : R_n R n) :
  @is_euclidean_smooth_submanifold R n 0 [set a].
Proof.
move=> b ab; change (b = a) in ab; subst b.
pose E := R_n R n.
pose N := inner_norm (@euclidean_inner_productP R n).
pose hN := inner_norm_real_norm (@euclidean_inner_productP R n).
pose T := [set x : E | N (x-a) < 1].
pose C := [set y : E | N (y-0) < 1].
pose f := fun x : E => x-a.
pose g := fun y : E => y+a.
have [Z plane] := @zero_dimensional_grassmann_exists R E.
have centre : T a by rewrite /T /= subrr /N inner_norm0 ltr01.
exists T, C, f, g, Z=> k; constructor.
- exact: (@norm_open_ball_domain_interior R E N hN a 1 a centre).
- exact: (@norm_ball_translation_diffeomorphism R E N hN a 1 k).
- apply/seteqP; split=> y.
  + move=> [x [xa Tx] xy]; have -> : y = 0 by rewrite -xy /f xa subrr.
    split; first exact: (plane 0).2 erefl.
    by rewrite /C /= subrr /N inner_norm0 ltr01.
  + move=> [Zy _]; have -> := (plane y).1 Zy.
    exists a; first by split.
    by rewrite /f subrr.
Qed.

Lemma mk2_10_8_zero_varifold_finite_support (V : set GB -> \bar R) (G K : set X) :
  is_integral_varifold V -> open G -> compact K -> G `<=` K ->
  finite_set (measure_support (varifold_weight V) `&` G).
Proof.
move=> [is_V [c [E [W [c_pos rect_E varifold_W series]]]]] open_G compact_K G_K.
pose mu := varifold_weight V.
pose S := \bigcup_i E i.
have [is_mu radon_mu] := allard_3_1 is_V.
have is_H := @hausdorff_measure_is_measure R X 0%N.
have weight := @rectifiable_varifold_weight R n 0 V (fun i => (c i)%:R) E W rect_E varifold_W series.
have finite_mass : (H (S `&` K) < +oo)%E.
  have covered : S `&` K `<=` \bigcup_i (E i `&` K).
    by move=> x [[i _ Ei] Kx]; exists i.
  have subadditive := @measure_indexed_cover R X nat H is_H _ setT
    (fun i => E i `&` K) (countableP _) covered.
  apply: le_lt_trans subadditive (le_lt_trans _ (radon_compact_finite radon_mu compact_K)).
  rewrite /mu weight /rectifiable_sum_measure.
  apply: nonnegative_sum_mono=> i _.
  have one_le : (1 <= ((c i)%:R:R)%:E)%E by rewrite lee_fin ler1n.
  by move: (lee_wpmul2r (measure_nonnegative is_H (E i `&` K)) one_le); rewrite mul1e.
have finite_SK : finite_set (S `&` K).
  apply: contrapT=> infinite_SK.
  by move: finite_mass; rewrite hausdorff_zero_counting_measure
    (@counting_measure_infinite R X _ infinite_SK) ltxx.
have closed_SK : closed (S `&` K) :=
  (@accessible_finite_set_closed X).1 (hausdorff_accessible (@metric_hausdorff R X)) _ finite_SK.
apply: (sub_finite_set (B := S `&` K)); last exact: finite_SK.
move=> a [support_a Ga]; split; last exact: G_K.
apply: contrapT=> off_S.
pose U := G `&` (~` (S `&` K)).
have open_U := openI open_G (closed_openC closed_SK).
have in_U : U a by split=> // -[Sa _]; exact: off_S Sa.
have null_U : mu U = 0%E.
  rewrite /mu weight /rectifiable_sum_measure; apply: nonnegative_sum_zero=> i _.
  suffices empty : E i `&` U = set0 by rewrite empty (measure_empty is_H) mule0.
  apply/seteqP; split=> // x [Ei [Gx off]]; exfalso; apply: off; split.
  - by exists i.
  - exact: G_K.
exact: (measure_support_neighborhood_law (measure_support_specification mu) a).1 support_a U open_U in_U null_U.
Qed.

Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variable V : set L -> \bar R.
Local Notation S := (measure_support (local_varifold_weight V) `&` U).

Theorem mk2_10_8_zero_dimensional_support :
  open U -> is_local_integral_varifold V ->
  countable S /\ exists C : set (set X),
    countable C /\ (forall A, C A -> @is_euclidean_smooth_submanifold R n 0 A) /\
    (\bigcup_(A in C) A) = S.
Proof.
move=> open_U integral_V.
have [K [G [compact_K open_G _ cover]]] := @open_set_compact_exhaustion R n U open_U.
pose W j := @allard_local_base_cut R n 0 U V (K j).
pose T j := measure_support (varifold_weight (W j)) `&` G j.
have integral_W j := @allard_local_integral_cut R n 0 U V (K j)
  open_U (compact_K j).1 (compact_K j).2 integral_V.
have finite_T j : finite_set (T j) :=
  @mk2_10_8_zero_varifold_finite_support (W j) (G j) (K j)
    (integral_W j) (open_G j).1 (compact_K j).1 (open_G j).2.
have weight j A : A `<=` K j -> varifold_weight (W j) A = local_varifold_weight V A.
  exact: local_varifold_weight_base_cut.
have support_cover : S `<=` \bigcup_j T j.
  move=> a [support_a Ua].
  have [j _ Ga] := cover a Ua.
  exists j=> //; split; last exact: Ga.
  apply/(measure_support_neighborhood_law (measure_support_specification (varifold_weight (W j))) a).
  move=> O open_O Oa null_O.
  have outside : (varifold_weight (W j) (O `&` G j) <= varifold_weight (W j) O)%E.
    exact (@measure_mono R X _ (allard_3_1 (integral_W j).1).1 (O `&` G j) O (fun _ hz => hz.1)).
  have OG_K : O `&` G j `<=` K j by move=> z hz; exact: (open_G j).2 z hz.2.
  rewrite null_O (weight j _ OG_K) in outside.
  have zero : local_varifold_weight V (O `&` G j) = 0%E.
    apply/le_anti/andP; split; first exact: outside.
    exact: measure_nonnegative (allard_local_weight_is_measure integral_V.1) _.
  exact: (measure_support_neighborhood_law (measure_support_specification (local_varifold_weight V)) a).1
    support_a _ (openI open_O (open_G j).1) (conj Oa Ga) zero.
have count_S : countable S.
  apply: sub_countable (subset_card_le support_cover) _.
  by apply: bigcup_countable (countableP setT) _=> j _; exact: finite_set_countable (finite_T j).
split; first exact: count_S.
pose C := (fun x : X => [set x]) @` S.
have union_S : (\bigcup_(A in C) A) = S.
  apply/seteqP; split=> a.
  - move=> [A [b bS <-] ab]; by rewrite ab.
  - by move=> aS; exists [set a]; [exists a|].
exists C; split.
- exact: sub_countable (card_image_le _ _) count_S.
- split; last exact: union_S.
  by move=> A [x xS <-]; exact: mk2_10_8_smooth_singleton.
Qed.

Corollary mk2_10_8_zero_dimensional_finite_class k :
  open U -> is_local_integral_varifold V -> has_countable_submanifold_measure_cover 0 k S.
Proof.
move=> open_U integral_V.
have [_ [C [countable_C [smooth_C union_C]]]] := mk2_10_8_zero_dimensional_support open_U integral_V.
exists C; constructor; first exact: countable_C.
- by move=> A CA; apply: euclidean_smooth_submanifold_class; exact: smooth_C.
- by rewrite /measure_almost_included union_C setDv (measure_empty (@hausdorff_measure_is_measure R X 0%N)).
Qed.

Corollary mk2_1_1_zero_dimensional_support :
  open U -> is_local_integral_varifold V ->
  (forall k alpha, (0 < k)%N -> 0 < alpha -> alpha < 1 ->
    @mk2_has_countable_manifold_cover R n 0 (fun A => @mk2_is_holder_submanifold R n 0 A k alpha) S) /\
  @mk2_has_countable_manifold_cover R n 0 (@is_euclidean_smooth_submanifold R n 0) S.
Proof.
move=> open_U integral_V.
have [_ [C [countable_C [smooth_C union_C]]]] := mk2_10_8_zero_dimensional_support open_U integral_V.
have smooth : @mk2_has_countable_manifold_cover R n 0 (@is_euclidean_smooth_submanifold R n 0) S.
  exists C; split; first exact: countable_C.
  split; first exact: smooth_C.
  by rewrite /measure_almost_included union_C setDv (measure_empty (@hausdorff_measure_is_measure R X 0%N)).
split; last exact: smooth.
move=> k alpha _ alpha0 alpha1.
exact: mk2_smooth_cover_is_holder alpha0 (ltW alpha1) smooth.
Qed.

Corollary mk2_10_8_zero_dimensional_weight_cover k :
  open U -> is_local_integral_varifold V ->
  exists C : set (set X), countable C /\ (forall A, C A -> @is_euclidean_submanifold R n 0 k A) /\
    measure_almost_everywhere (local_varifold_weight V) (\bigcup_(A in C) A).
Proof.
move=> open_U integral_V.
have [_ [C [countable_C [smooth_C union_C]]]] := mk2_10_8_zero_dimensional_support open_U integral_V.
exists C; split; first exact: countable_C.
split; first by move=> A CA; apply: euclidean_smooth_submanifold_class; exact: smooth_C.
have is_V := integral_V.1.
have measure_mu := allard_local_weight_is_measure is_V.
have off_support := @allard_support_complement_null R n (local_varifold_weight V) measure_mu.
have off_domain : local_varifold_weight V (~` U) = 0%E.
  exact: (@allard_local_weight_null_outside R n 0 U V _ is_V (fun _ hx => hx)).
rewrite /measure_almost_everywhere union_C setCI.
exact (@measure_null_union R X (local_varifold_weight V) measure_mu
  (~` measure_support (local_varifold_weight V)) (~` U) off_support off_domain).
Qed.

End ZeroDimensionalSupport.
