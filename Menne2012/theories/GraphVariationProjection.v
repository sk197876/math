(** Menne (2012), 2.6, p. 13. At a differentiability point of
    a graph sheet the tangent projection is the orthogonal
    projection onto the image of its differential. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals matrix.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP FiniteCoordinates EuclideanRectangularAdjoint AdjointLaws.
From Allard Require Import AllardOrthogonalProjectors.
From Simon1983 Require Import ChartTangentProjection.
From Menne2012 Require Import GraphVariationCoordinates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GraphVariationProjection.
Variables (R : realType) (m n : nat).
Local Notation E d := (R_n R d).
Local Notation P d := (@euclidean_inner_product R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation mat := (@menne2012_2_6_matrix R).

Theorem menne2012_2_6_chart_projector_matrix (J : Hom (E m) (E n))
    (p : Hom (E n) (E m)) (S : Hom (E n) (E n)) :
  cancel J p ->
  is_orthogonal_projector (IP n) (@coordinate_basisP R n) m S ->
  (forall z, S z = z <-> exists x, J x = z) ->
  (mat J)^T *m mat J \in unitmx ->
  mat S = mat J *m invmx ((mat J)^T *m mat J) *m (mat J)^T.
Proof.
move=> pJ projector range_J invertible.
apply: (@simon_7_1_chart_projection_formula R m n (mat J) (mat S) invertible).
- have self_adjoint : euclidean_rectangular_adjoint S = S.
    apply: hom_ext=> y; apply: (@inner_vectors_ext R (E n) (P n) (IP n))=> x.
    rewrite euclidean_rectangular_adjoint_pairing.
    exact: orthogonal_projector_symmetric projector x y.
  by rewrite -menne2012_2_6_matrix_adjoint self_adjoint.
- rewrite -menne2012_2_6_matrix_compose.
  suffices same : hom_comp S J = J by rewrite same.
  apply: hom_ext=> x; rewrite hom_compE; apply/(range_J (J x)).
  by exists x.
- exists (mat (hom_comp p S)); rewrite -menne2012_2_6_matrix_compose.
  suffices same : S = hom_comp J (hom_comp p S) by rewrite -same.
  apply: hom_ext=> z; rewrite !hom_compE.
  have [x eq] := (range_J (S z)).1 (orthogonal_projector_idempotent projector z).
  by rewrite -eq pJ.
Qed.

End GraphVariationProjection.
