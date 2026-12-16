(** Kolasiński, Lemma 9.6, translation to a good point. The
    scale-one similarity preserves the integral varifold, first
    variation zero, and the normalised masses of centred balls. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness NormMetric MetricSubsetBackground MetricClosedBalls MeasureUP MeasureBasic
  MeasureRestriction MetricDensities PositiveRadiusEventualCongruence PartialFunctionUP
  MeasureApproximateTangentUP MeasureApproximateTangentCriterion.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalVarifoldSimilarity AllardLocalFirstVariation AllardCompactnessStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayTranslation.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation XN := (real_norm_metric_space (inner_norm_real_norm IP)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation L U := (@metric_subset R GB (pi @^-1` U)).
Variables (U : set X) (V : set (L U) -> \bar R) (a : X).
Local Notation mu := (local_varifold_weight V).
Local Notation f := ((@allard_similarity R n 1 a) : X -> X).
Local Notation g := ((@allard_similarity_inverse R n 1 a) : X -> X).
Local Notation U' := (g @^-1` U).

Theorem mk2_9_6_translate_stationary_similarity (image_domain : forall x, U' (f x) <-> U x) :
  open U -> is_local_integral_varifold V ->
  @allard_local_total_first_variation R n k U V U = 0%E ->
  let W := @allard_local_similarity R n k 1 a U U' image_domain V in
    open U' /\ is_local_integral_varifold W /\
    @allard_local_total_first_variation R n k U' W U' = 0%E /\
    (forall A, local_varifold_weight W A = mu (g @` A)) /\
    forall x b, partial_function_graph (metric_density k (local_varifold_weight W)) (f x) b <->
      partial_function_graph (metric_density k mu) x b.
Proof.
move=> open_U integral_V stationary W.
have inverse_g := @allard_similarityK R n 1 a ltr01.
have open_U' : open U'.
  exact: ((@continuousP X X g).1 (@allard_similarity_inverse_continuous R n 1 a ltr01) U open_U).
have integral_W : is_local_integral_varifold W.
  exact (@allard_local_similarity_integral R n k 1 a ltr01 U U' image_domain open_U' V integral_V).
have stationary_W : @allard_local_total_first_variation R n k U' W U' = 0%E.
  have bound := @allard_local_similarity_variation R n k 1 a ltr01 U U' image_domain
    open_U' V U' integral_V.1 open_U'.
  have preimage_domain : f @^-1` U' = U.
    apply/seteqP; split=> x.
    - exact: (image_domain x).1.
    exact: (image_domain x).2.
  rewrite preimage_domain stationary mule0 in bound.
  apply/eqP; rewrite eq_le bound.
  exact: measure_nonnegative (allard_local_total_first_variation_is_measure integral_W.1) _.
pose nu := local_varifold_weight W.
have mass A : nu A = mu (g @` A).
  rewrite (@allard_similarity_inverse_image R n 1 a ltr01).
  by rewrite /nu /W allard_local_similarity_weight expr1n mul1e.
split=> //; split=> //; split=> //; split=> // x b.
have scaling A : (nu (f @` A) = ((1:R)^+k)%:E * mu A)%E.
  rewrite expr1n mul1e mass.
  have equal : g @` (f @` A) = A.
    apply/seteqP; split.
    - by move=> y [z [w Aw <-] <-]; rewrite inverse_g.
    move=> y Ay; exists (f y); first by exists y.
    by rewrite inverse_g.
  by rewrite equal.
have ratios t : 0 < t < 1 -> metric_ball_density k nu (f x) t = metric_ball_density k mu x t.
  move=> /andP[t0 _].
  have compare := @allard_similarity_ball_density R n k 1 a ltr01 mu nu x t t0 scaling.
  by rewrite mul1r in compare.
have [upper lower] := @positive_radius_limits_eventual_congr R
  (metric_ball_density k nu (f x)) (metric_ball_density k mu x) 1 ltr01 ratios.
by rewrite !metric_density_graph /upper_metric_density /lower_metric_density upper lower.
Qed.

Theorem mk2_9_6_translate_stationary :
  open U -> is_local_integral_varifold V ->
  @allard_local_total_first_variation R n k U V U = 0%E ->
  exists W : set (L U') -> \bar R,
    open U' /\ is_local_integral_varifold W /\
    @allard_local_total_first_variation R n k U' W U' = 0%E /\
    (forall A, local_varifold_weight W A = mu (g @` A)) /\
    forall x b, partial_function_graph (metric_density k (local_varifold_weight W)) (f x) b <->
      partial_function_graph (metric_density k mu) x b.
Proof.
move=> open_U integral_V stationary.
have image_domain x : U' (f x) <-> U x.
  change (U (g (f x)) <-> U x).
  by rewrite (@allard_similarityK R n 1 a ltr01).
exists (@allard_local_similarity R n k 1 a U U' image_domain V).
exact: (mk2_9_6_translate_stationary_similarity image_domain open_U integral_V stationary).
Qed.

(** Translation keeps all directional cone densities at the
    corresponding base points, so the approximate tangent cone has
    the same vectors. This uses the weight law of the translated
    varifold and the criterion of Federer 3.2.16. *)
Theorem mk2_9_6_translate_tangent_cone (nu : set X -> \bar R) (x v : X) :
  is_measure mu -> is_measure nu -> (forall A, nu A = mu (g @` A)) ->
  measure_approximate_tangent_cone (inner_norm_real_norm IP) nu k (f x) v <->
  measure_approximate_tangent_cone (inner_norm_real_norm IP) mu k x v.
Proof.
move=> measure_mu measure_nu weight.
pose N := inner_norm IP.
pose cone y e := @approximate_direction_cone R (R_n R n) N y v e.
have cone_preimage e : f @^-1` (cone (f x) e) = cone x e.
  have difference y : f y-f x = y-x.
    by rewrite /allard_similarity !scale1r opprB addrA subrK.
  apply/seteqP; split=> y [t [t0 near]]; exists t; split=> //.
  - by move: near; rewrite difference.
  by rewrite difference.
have ball_preimage r : f @^-1` (@metric_closed_ball R XN (f x) r) = @metric_closed_ball R XN x r.
  by have h := @allard_similarity_closed_ball R n 1 a ltr01 x r; rewrite mul1r in h.
have upper_eq e :
    @upper_metric_density R XN k (measure_restrict nu (cone (f x) e)) (f x) =
    @upper_metric_density R XN k (measure_restrict mu (cone x e)) x.
  have ratio_eq r : 0 < r < 1 ->
      @metric_ball_density R XN k (measure_restrict nu (cone (f x) e)) (f x) r =
      @metric_ball_density R XN k (measure_restrict mu (cone x e)) x r.
    move=> _.
    rewrite /metric_ball_density /measure_restrict weight (@allard_similarity_inverse_image R n 1 a ltr01).
    by rewrite preimage_setI cone_preimage ball_preimage.
  exact: (@positive_radius_limits_eventual_congr R _ _ 1 ltr01 ratio_eq).1.
rewrite !(@measure_approximate_tangent_directional_criterion R (R_n R n) N (inner_norm_real_norm IP))
  //; split=> direction e e0.
- by rewrite -(upper_eq e); exact: direction e e0.
by rewrite (upper_eq e); exact: direction e e0.
Qed.

End DecayTranslation.
