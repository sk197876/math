(** Menne (2012), 2.6, p. 13. The graph computation uses
    orthonormal coordinates. These identities compare its
    matrices with the intrinsic maps used for area. *)
From mathcomp Require Import all_boot all_order all_algebra reals matrix perm.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerProductLaws FiniteCoordinates CoordinateProjection EuclideanCoordinateTopology
  EuclideanLinearMaps EuclideanRectangularAdjoint EuclideanLebesgueDeterminant
  EuclideanGramDifferentialAlgebra ExteriorLeibniz PermutationIndexParity
  TraceDefinition OrthonormalFamilies OrthonormalParseval EuclideanStiefelInnerSplitting.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section GraphVariationCoordinates.
Variable R : realType.
Local Notation E d := (R_n R d).
Local Notation e d := (@coordinate_basis R d).

Definition menne2012_2_6_matrix m n (A : Hom (E m) (E n)) : 'M[R]_(n,m) :=
  \matrix_(i,j) (A (e m j)) i.
Local Notation mat := menne2012_2_6_matrix.

Lemma menne2012_2_6_matrix_identity m :
  mat (hom_of_linear (linear_id (E m))) = 1%:M.
Proof.
apply/matrixP=> i j; rewrite /mat !mxE hom_of_linearE /coordinate_basis ffunE.
by case: (i == j).
Qed.

Lemma menne2012_2_6_matrix_add m n (A B : Hom (E m) (E n)) :
  mat (A+B) = mat A+mat B.
Proof. by apply/matrixP=> i j; rewrite /mat !mxE hom_addE ffunE. Qed.

Lemma menne2012_2_6_matrix_scale m n (A : Hom (E m) (E n)) a :
  mat (a *: A) = a *: mat A.
Proof. by apply/matrixP=> i j; rewrite /mat !mxE hom_scaleE ffunE. Qed.

Lemma menne2012_2_6_matrix_compose m n l (A : Hom (E m) (E n)) (B : Hom (E n) (E l)) :
  mat (hom_comp B A) = mat B *m mat A.
Proof.
apply/matrixP=> i j; rewrite /mat !mxE hom_compE.
have expansion (v : E n) : B v = \sum_a v a *: B (e n a).
  rewrite -{1}(euclidean_coordinate_expansion v).
  by rewrite -(hom_as_linearE B) linear_sum; apply: eq_bigr=> a _; rewrite linearZ hom_as_linearE.
rewrite expansion sum_ffunE.
apply: eq_bigr=> a _.
by rewrite ffunE !mxE; exact: mulrC.
Qed.

Lemma menne2012_2_6_matrix_adjoint m n (A : Hom (E m) (E n)) :
  mat (euclidean_rectangular_adjoint A) = (mat A)^T.
Proof.
apply/matrixP=> i j; rewrite /mat !mxE.
rewrite -(euclidean_inner_basis (euclidean_rectangular_adjoint A (e n j)) i)
  (inner_symmetric (@euclidean_inner_productP R m)) euclidean_rectangular_adjoint_pairing.
exact: euclidean_inner_basis.
Qed.

Lemma menne2012_2_6_matrix_determinant m (A : Hom (E m) (E m)) :
  \det (mat A) = euclidean_det (hom_as_linear A).
Proof.
rewrite -[LHS]det_tr /determinant /euclidean_det.
have columns i : hom_as_linear A (e m i) = \sum_j (A (e m i)) j *: e m j.
  by rewrite hom_as_linearE; exact: esym (euclidean_coordinate_expansion (A (e m i))).
rewrite (det_formula (euclidean_two_nonzero R) (@coordinate_basisP R m) columns).
apply: eq_bigr=> s _.
rewrite (permutation_index_parity (euclidean_two_nonzero R)).
congr (_ * _); by apply: eq_bigr=> i _; rewrite /mat !mxE.
Qed.

Lemma menne2012_2_6_matrix_trace m (A : Hom (E m) (E m)) :
  \tr (mat A) = @trace_Hom R (euclidean_two_nonzero R) (E m)
    (Finite.clone 'I_m _) (e m) (@coordinate_basisP R m) A.
Proof.
rewrite /mxtrace trace_HomE; apply: eq_bigr=> i _.
rewrite /mat mxE
  (@orthonormal_basis_inner_coordinate R (E m) (@euclidean_inner_product R m)
    (@euclidean_inner_productP R m) (Finite.clone 'I_m _) (e m)
    (@euclidean_coordinate_orthonormal_family R m) (@coordinate_basisP R m)).
by rewrite euclidean_inner_basis.
Qed.

Theorem menne2012_2_6_matrix_graph_gram m n (L : Hom (E m) (E n)) :
  \det (1%:M+(mat L)^T *m mat L) =
  euclidean_det (hom_as_linear (hom_of_linear (linear_id (E m))+euclidean_gram_map L)).
Proof.
rewrite -menne2012_2_6_matrix_determinant menne2012_2_6_matrix_add menne2012_2_6_matrix_identity.
by rewrite /euclidean_gram_map menne2012_2_6_matrix_compose menne2012_2_6_matrix_adjoint.
Qed.

End GraphVariationCoordinates.
