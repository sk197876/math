(** MK2, proof of Lemma 9.13. The vertical components of
    the mean curvature are continuous in graph coordinates.
    Allard's normal-field identity expresses them through
    the differential of the smooth tangent projector. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLinearMaps FiniteCoordinates CoordinateProjection InnerProductUP InnerProductLaws
  InnerMetric InnerNorm HilbertFormCompactness RealMetricBackground RealNormUP NormMetric
  NormRegularity NormRegularityOperations NormRegularityBilinear NormClassOneUP NormClassHigherDerivative
  NormClassZeroTopology EuclideanHomInnerCharts EuclideanRectangularAdjoint EuclideanSubmanifoldUP.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteMeanCurvature
  AllardFiniteTangentProjector AllardFiniteMeanCurvatureProjector.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonMeanCurvatureData.
Variables (R : realType) (k l n : nat).
Local Notation E d := (R_n R d).
Local Notation P d := (@euclidean_inner_product R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation T := (Hom (E n) (E n)).
Local Notation hT := (inner_norm_real_norm (@euclidean_hom_inner_productP R n n)).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Variables (A : set (X k)) (w : X k -> X n) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation U := (p @^-1` A).
Local Notation M := (w @` A).
Local Notation tau := (@allard_finite_tangent_projector R n k).
Local Notation Rm := (real_line_metric R).

Theorem mk2_9_13_comparison_mean_curvature_data (S : E n -> T) (J : X k -> R) :
  @is_euclidean_submanifold R n k 2 M ->
  norm_class_all_orders (hN k) (hN n) A w ->
  norm_class_all_orders (hN n) hT U S ->
  (forall z, M z -> S z = tau M z) ->
  (forall x, A x -> p (w x) = x) ->
  norm_class (hN k) hAbs A J 0%N ->
  exists H : X n -> E n,
    (forall z, M z -> @allard_is_finite_mean_curvature R n k M z (H z)) /\
    forall a (x : X k), A x ->
      (fun y : X k => (J y * q (H (w y)) a : Rm)) @ nbhs x -->
        (J x * q (H (w x)) a : Rm).
Proof.
move=> manifold smooth_w smooth_S agrees section continuous_J.
have existence z : exists h : E n, M z -> @allard_is_finite_mean_curvature R n k M z h.
  case: (pselect (M z))=> Mz; last by exists 0.
  have [b second] := @allard_2_5_1_local_second_fundamental_form R n k M z manifold Mz.
  have [h [curvature _]] := @allard_2_5_2_finite_mean_curvature R n k M z b manifold Mz second.
  by exists h.
have [H curvature] := choice existence.
exists H; split=> //.
move=> a x Ax.
have [DS first] := (norm_class_firstP (hN n) hT U S).1 (smooth_S 1%N).
pose v := euclidean_rectangular_adjoint q (@coordinate_basis R l a).
have [g [continuous_g pairing]] := @allard_2_5_2_mean_curvature_pairing_continuous R n k
  M U H v S DS manifold (fun z Mz _ => agrees z Mz) first curvature.
have maps y : A y -> U (w y).
  by move=> Ay; change (A (p (w y))); rewrite section.
have continuous_pull : norm_class (hN k) hAbs A (fun y => g (w y)) 0%N.
  exact: (@norm_class_compose_on R (E k) (E n) R^o (N k) (N n) abs
    (hN k) (hN n) hAbs A U w g 0%N maps (smooth_w 0%N) ((norm_class_zeroP (hN n) hAbs U g).2 continuous_g)).
have continuous_product := @norm_class_scalar_product R (E k) R^o (N k) abs (hN k) hAbs A
  J (fun y => g (w y)) 0%N continuous_J continuous_pull.
pose density y := J y * q (H (w y)) a.
have density_agrees y : A y -> J y * g (w y) = density y.
  move=> Ay; have My : M (w y) by exists y.
  rewrite (pairing _ My (maps y Ay)) /v /density
    (inner_symmetric (IP n) (euclidean_rectangular_adjoint q _))
    euclidean_rectangular_adjoint_pairing euclidean_inner_basis.
  by [].
have continuous_density : norm_class_zero (N k) abs A density.
  exact: (@norm_class_zero_domain_agreement R (E k) R^o (N k) abs A
    (fun y => J y*g (w y)) density density_agrees (norm_class_continuous continuous_product)).
move=> W hW.
have [e e0 inside] := (metricType_numDomainType.nbhs_mdistP (density x : Rm) W).1 hW.
have [d [d0 nearby]] := @norm_class_zero_local_control R (E k) R^o (N k) abs (hN k) A density
  x e continuous_density Ax e0.
apply: (metricType_numDomainType.nbhs_mdistP x _).2.
exists d=> // y yd; apply: inside.
change (is_true (mdist x y < d)) in yd.
rewrite inner_metric_distanceE -[x-y]opprB inner_normN in yd.
have small := (nearby y yd).2.
change (is_true (mdist (density x : Rm) (density y : Rm) < e)).
by rewrite real_line_metric_distanceE -[density x-density y]opprB normrN.
Qed.

End DecayComparisonMeanCurvatureData.
