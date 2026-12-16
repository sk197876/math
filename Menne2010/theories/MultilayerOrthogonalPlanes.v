(** Menne (2010), proof of Lemma 3.11, p. 384. For the
    orthogonal change of coordinates, Allard's image-plane
    projector is the conjugate of the original projector and
    the tangential Jacobian is one. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerProductUP
  Hom FiniteCoordinates OrthogonalMaps AdjointUP AdjointCriteria EuclideanRectangularAdjoint EuclideanLinearJacobian
  TangentIsometryPartialJacobian HomInner HomInnerCoordinates LinearBasis FiniteDimension FiniteBasisCriterion OrthonormalFamilies
  EuclideanStiefelInnerSplitting.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardProjectionFormula
  AllardJacobians AllardImageVarifoldMaps.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerOrthogonalPlanes.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation dot := (@euclidean_inner_product R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation G := (projection_grassmann R n k).
Local Notation P S := (set_val S : Hom E E).
Variable u : {linear E -> E}.
Local Notation L := (hom_of_linear u).
Local Notation uT := (euclidean_rectangular_adjoint L).
Hypothesis orthogonal_u : is_orthogonal_map dot dot u.

Lemma menne_3_11_orthogonal_tangent_jacobian (S : G) :
  euclidean_linear_jacobian k (hom_comp L (P S)) = 1.
Proof.
have [frame [j [_ frame_S orthogonal_j basis_j _]]] := orthogonal_projector_frame_map (projection_grassmannP S).
rewrite frame_S (jacobian_frame_projector_factor L orthogonal_j basis_j).
apply: euclidean_orthogonal_top_jacobian_one=> x y.
by rewrite !hom_as_linearE !hom_compE !hom_of_linearE orthogonal_u orthogonal_j.
Qed.

Lemma menne_3_11_orthogonal_adjoint_left_inverse x : uT (u x) = x.
Proof.
have adjacent : is_adjoint dot dot u (hom_as_linear uT).
  move=> y z.
  rewrite hom_as_linearE -[u y]hom_of_linearE.
  exact: euclidean_rectangular_adjoint_pairing.
have inverse := (orthogonal_iff_adjoint_left_inverse IP adjacent).1 orthogonal_u.
exact: inverse.
Qed.

Theorem menne_3_11_orthogonal_image_plane (S : G) x :
  P (projection_grassmann_image L S) (u x) = u (P S x).
Proof.
have laws := projection_grassmannP S.
have operator y : projection_formula_operator L (P S) y = y.
  rewrite projection_formula_operatorE hom_of_linearE menne_3_11_orthogonal_adjoint_left_inverse.
  by rewrite (orthogonal_projector_idempotent laws) addrAC subrr add0r.
have injective_operator : injective (projection_formula_operator L (P S)).
  by move=> y z; rewrite !operator.
have inverse y : @projection_formula_inverse R n n L (P S) injective_operator y = y.
  exact: (etrans (congr1 (@projection_formula_inverse R n n L (P S) injective_operator) (esym (operator y)))
    (@projection_formula_inverseK R n n L (P S) injective_operator y)).
rewrite (@projection_grassmann_imageE R n k L S injective_operator) projection_formula_mapE
  menne_3_11_orthogonal_adjoint_left_inverse inverse hom_of_linearE.
by [].
Qed.

Lemma menne_3_11_orthogonal_hilbert_pairing (A B A' B' : Hom E E) :
  (forall x, A' (u x) = u (A x)) -> (forall x, B' (u x) = u (B x)) ->
  hom_inner IP IP (@coordinate_basisP R n) A' B' = hom_inner IP IP (@coordinate_basisP R n) A B.
Proof.
move=> A_equivariant B_equivariant.
pose h := @coordinate_basisP R n.
pose e := @coordinate_basis R n.
pose u_e i := u (e i).
have orthonormal_e : orthonormal_family dot e := @euclidean_coordinate_orthonormal_family R n.
have orthonormal_u_e : orthonormal_family dot u_e.
  by move=> i j; rewrite /u_e orthogonal_u orthonormal_e.
have basis_u_e : is_basis u_e.
  apply: (@finite_independent_basis R (finite_basis_vect h) n u_e).
  - by rewrite finite_basis_dimension card_ord.
  - exact: (orthonormal_independent IP orthonormal_u_e).
rewrite (hom_inner_orthonormal_sum IP IP h basis_u_e orthonormal_u_e)
  (hom_inner_orthonormal_sum IP IP h h orthonormal_e).
by apply: eq_bigr=> i _; rewrite /u_e A_equivariant B_equivariant orthogonal_u.
Qed.

Lemma menne_3_11_orthogonal_grassmann_distance (S T : G) :
  mdist (projection_grassmann_image L S) (projection_grassmann_image L T) = mdist S T.
Proof.
have sub_eval (A B : Hom E E) x : (A-B) x = A x-B x.
  exact: (zmod_morphism_linear (hom_eval_linear x) A B).
rewrite !projection_grassmann_distanceE /hom_norm.
apply: inner_norm_value; first exact: inner_norm_nonnegative.
rewrite inner_norm_sqr; symmetry.
by apply: menne_3_11_orthogonal_hilbert_pairing=> x;
  rewrite !sub_eval !menne_3_11_orthogonal_image_plane linearB.
Qed.

End MultilayerOrthogonalPlanes.
