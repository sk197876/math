(** MK2, proof of Lemma 9.13. The smooth chart projector
    agrees with Allard's tangent projector on the comparison
    graph, and its fixed space is the image of the chart differential. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm InnerProductUP InnerProductLaws HilbertFormCompactness
  GrassmannHomogeneousSpace EuclideanHomInnerCharts RealNormUP NormMetric NormRegularity
  NormRegularityOperations NormDifferentialUP NormDifferentialLinear NormFiniteLinearBound
  NormOpenDomainLaws NormBoundedLinearTopology TangentConeUP EuclideanSubmanifoldUP.
From Allard Require Import AllardOrthogonalProjectors AllardFiniteTangentProjector
  AllardSubmanifoldCharts AllardZeroSetTangencyOpen.
From MK2 Require Import DecayComparisonChart.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonProjectorData.
Variables (R : realType) (k n : nat).
Local Notation E d := (R_n R d).
Local Notation P d := (@euclidean_inner_product R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation T := (Hom (E n) (E n)).
Local Notation hT := (inner_norm_real_norm (@euclidean_hom_inner_productP R n n)).
Local Notation Tan := (norm_tangent_cone (N n)).
Local Notation tau := (@allard_finite_tangent_projector R n k).
Local Notation B := (@coordinate_basisP R n).
Variables (A : set (E k)) (w : E k -> E n) (p : Hom (E n) (E k)).
Local Notation M := (w @` A).
Local Notation U := (p @^-1` A).

Theorem mk2_9_13_comparison_projector_data (J : E k -> Hom (E k) (E n)) (a : E n) :
  M a -> @is_euclidean_submanifold R n k 2 M ->
  norm_class_all_orders (hN k) (hN n) A w -> (forall x, A x -> p (w x) = x) ->
  (forall x, A x -> has_norm_differential (N k) (N n) A w x (J x)) ->
  exists S : E n -> T,
    [ /\ norm_class_all_orders (hN n) hT U S,
      (forall z, M z -> S z = tau M z),
      (forall z, M z -> is_orthogonal_projector (IP n) B k (S z) /\
        forall v, (exists y, S z y = v) <-> Tan M z v) &
      forall x v, A x -> (S (w x) v = v <-> exists y, J x y = v) ].
Proof.
move=> Ma manifold smooth section diff_J.
have chart := @mk2_9_13_comparison_graph_open_chart R n k A p w a smooth section Ma.
have [Dw [S [_ smooth_S projector]]] :=
  @mk2_9_13_comparison_graph_smooth_tangent_projector R n k A p w a smooth section Ma.
have agrees z : M z -> S z = tau M z.
  move=> Mz.
  have original := @allard_finite_tangent_projector_specification R n k M 2%N z isT manifold Mz.
  have comparison : @allard_is_finite_tangent_projector R n k M z (S z).
    have [_ [W [same_W _]]] := original.
    have [is_S range_S] := projector z Mz.
    split; first exact: Mz.
    exists W; split; first exact: same_W.
    rewrite /is_grassmann_projection -same_W; split.
    - by move=> y; apply/(range_S (S z y)); exists y.
    - move=> y v Tv; have [u <-] := (range_S v).2 Tv.
      by rewrite (bilBl (inner_bilinear (IP n))) -(orthogonal_projector_symmetric is_S y u)
        -(orthogonal_projector_symmetric is_S (S z y) u) (orthogonal_projector_idempotent is_S) subrr.
  exact: (@allard_finite_tangent_projector_unique R n k M z (S z) (tau M z) comparison original).
exists S; split=> // x v Ax.
have Mx : M (w x) by exists x.
have Ux : U (w x) by change (A (p (w x))); rewrite section.
have open_U := submanifold_chart_open_domain chart.
have bounded_p := @norm_finite_linear_bounded R (E n) (E k) (N n) (N k) (hN n) (hN k) n _ B p.
have dp := @norm_differential_linear R (E n) (E k) (N n) (N k) (hN n) (hN k)
  U (w x) p (open_norm_domain_interior open_U Ux) bounded_p.
have at_base : has_norm_differential (N k) (N n) A w (p (w x)) (J x).
  by rewrite (section x Ax); exact: (diff_J x Ax).
have [_ _ plane] := submanifold_chart_tangent chart Mx Ux dp at_base.
have [is_S range_S] := projector _ Mx.
rewrite plane in range_S.
split.
- move=> fix_v.
  have [u _ same] := (range_S v).1 (ex_intro _ v fix_v).
  by exists u.
- move=> [u image].
  have in_range : (J x @` setT) v by exists u.
  have [y from_projector] := (range_S v).2 in_range.
  by rewrite -from_projector (orthogonal_projector_idempotent is_S y).
Qed.

End DecayComparisonProjectorData.
