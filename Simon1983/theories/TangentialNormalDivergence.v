(** Simon (1983), Section 7, pp. 45–46, equations (7.5') and (7.6).
    The pointwise tangential divergence splits into the divergence
    of the tangent part and the normal mean-curvature pairing. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerProductUP InnerNorm HomInner TangentConeUP
  HilbertFormCompactness NormDifferentialUP NormDifferentialArithmetic
  NormDifferentialDirectional NormDifferentialLocal EuclideanSubmanifoldUP.
From Allard Require Import AllardOrthogonalProjectors AllardFiniteTangentProjector AllardFiniteMeanCurvature.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TangentialNormalDivergence.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation bP := (@coordinate_basisP R n).
Local Notation IP := (hom_inner hP hP bP).
Variables (M W : set E) (a H : E).
Local Notation tangent z := (norm_tangent_cone N M z).
Local Notation T := (@allard_finite_tangent_projector R n k M a).
Local Notation curvature := (@allard_is_finite_mean_curvature R n k M a H).

Lemma simon_7_5_normal_divergence (G : E -> E) (D : Hom E E) :
  @is_euclidean_submanifold R n k 2 M -> M a ->
  curvature ->
  (forall z u, M z -> W z -> tangent z u -> P u (G z) = 0) ->
  has_norm_differential N N W G a D ->
  IP D T = -P (G a) H.
Proof.
move=> manifold at_a [_ normal_divergence] normal diff.
have projector := @allard_finite_tangent_projector_rank R n k M 2%N a isT manifold at_a.
have idempotent : hom_comp (hom_comp D T) T = hom_comp D T.
  by apply: hom_ext=> x; rewrite !hom_compE (orthogonal_projector_idempotent projector).
have remove_T : IP (hom_comp D T) T = IP D T.
  by rewrite (allard_2_3_5 projector (hom_comp D T)).2 idempotent -(allard_2_3_5 projector D).2.
by rewrite -remove_T; exact: normal_divergence W G D normal diff.
Qed.

Theorem simon_7_6_tangential_divergence_split
    (G Gtan Gnor : E -> E) (D Dtan Dnor : Hom E E) :
  @is_euclidean_submanifold R n k 2 M -> M a ->
  curvature ->
  (forall z, W z -> G z = Gtan z+Gnor z) ->
  tangent a (Gtan a) ->
  (forall z u, M z -> W z -> tangent z u -> P u (Gnor z) = 0) ->
  has_norm_differential N N W G a D ->
  has_norm_differential N N W Gtan a Dtan ->
  has_norm_differential N N W Gnor a Dnor ->
  IP D T = IP Dtan T-P (G a) H.
Proof.
move=> manifold at_a mean split_field tangent_value normal diff diff_tan diff_nor.
have in_W := norm_domain_interior_member hN (norm_differential_interior diff).
have sum := norm_differential_add hN diff_tan diff_nor.
have sum_G := @norm_differential_domain_agreement R E E N N hN W
  (fun z => Gtan z+Gnor z) G a (Dtan+Dnor) (fun z Wz => esym (split_field z Wz)) sum.
have same := @norm_differential_unique R E E N N hN hN W G a D (Dtan+Dnor) diff sum_G.
have nor := simon_7_5_normal_divergence manifold at_a mean normal diff_nor.
rewrite same (bilDl (inner_bilinear (hom_inner_productP hP hP bP))) nor.
by rewrite (split_field a in_W) (bilDl (inner_bilinear hP)) (mean.1 _ tangent_value) add0r.
Qed.

End TangentialNormalDivergence.
