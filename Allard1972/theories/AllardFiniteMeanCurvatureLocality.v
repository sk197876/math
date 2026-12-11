(** Allard (1972), 2.5(2), p. 424. The defining normal-field
    identity for mean curvature is local on the ambient open set.
    This is used on the coincident comparison graphs of MK2 9.13. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormMetric EuclideanSubmanifoldUP
  TangentConeUP TangentConeClosure NormBoundedLinearTopology NormLinearDomainLaws
  NormDifferentialUP NormDifferentialLocal.
From Allard Require Import AllardFiniteTangentProjector AllardFiniteMeanCurvature.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FiniteMeanCurvatureLocality.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation X := (real_norm_metric_space hN).
Local Notation tangent M z := (norm_tangent_cone N M z).
Local Notation projection := (@allard_finite_tangent_projector R n k).
Variables (M M' : set E) (O : set X) (a H : E).

Theorem allard_finite_mean_curvature_local_agreement :
  @is_euclidean_submanifold R n k 2 M -> @is_euclidean_submanifold R n k 2 M' ->
  open O -> O a -> M a -> (forall z, O z -> (M z <-> M' z)) ->
  @allard_is_finite_mean_curvature R n k M a H ->
  @allard_is_finite_mean_curvature R n k M' a H.
Proof.
move=> manifold manifold' open_O a_O a_M agreement [normal divergence].
have inside z : O z -> norm_domain_interior N O z.
  move=> z_O; apply: (norm_domain_interior_neighbourhood hN O z).2.
  exact: open_nbhs_nbhs (conj open_O z_O).
have cones z : O z -> tangent M z = tangent M' z.
  move=> z_O; have [d [d0 small]] := inside z z_O.
  apply: (@norm_tangent_local_agreement R E N M M' z d d0)=> x close.
  apply: agreement; have nearby := small (x-z) close.
  by rewrite addrC subrK in nearby.
have a_M' := (agreement a a_O).1 a_M.
have same_projection : projection M a = projection M' a.
  apply: (@allard_finite_tangent_projector_unique R n k M a).
  - exact: (@allard_finite_tangent_projector_specification R n k M 2%N a isT manifold a_M).
  - have [_ [T [tangent_T projector_T]]] :=
      @allard_finite_tangent_projector_specification R n k M' 2%N a isT manifold' a_M'.
    split=> //; exists T; by rewrite (cones a a_O).
split; first by rewrite -(cones a a_O).
move=> W field D normal' differential.
have local_domain : norm_domain_interior N (W `&` O) a.
  exact: norm_domain_intersection_interior (norm_differential_interior differential) (inside a a_O).
have local_differential := norm_differential_restrict (@subIsetl E W O) local_domain differential.
have local_normal z u : M z -> (W `&` O) z -> tangent M z u ->
    euclidean_inner_product u (field z) = 0.
  move=> z_M [z_W z_O] u_T.
  apply: normal' ((agreement z z_O).1 z_M) z_W _.
  by rewrite -(cones z z_O).
rewrite -same_projection.
exact: divergence (W `&` O) field D local_normal local_differential.
Qed.

End FiniteMeanCurvatureLocality.
