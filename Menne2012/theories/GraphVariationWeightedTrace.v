(** Menne (2012), 2.6, p. 13. At a differentiability point of
    a graph sheet the projected divergence of the vertical test,
    multiplied by the chart Jacobian, equals the area differential
    applied to the differential of the test on the base. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals topology matrix.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerProductLaws FiniteCoordinates EuclideanLinearMaps HomInner HomInnerTrace
  AdjointUP EuclideanRectangularAdjoint EuclideanLinearJacobian EuclideanBlockLinearMaps
  RealNormUP NormDifferentialUP ParametricAreaIntegrand NonparametricAreaIntegrand.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardOrthogonalProjectors
  AllardFirstVariation.
From Menne2012 Require Import GraphVariationTrace GraphVariationCoordinates GraphVariationEnergy GraphVariationProjection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GraphVariationWeightedTrace.
Variables (R : realType) (m n d : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R n).
Local Notation E := (R_n R d).
Local Notation P := (@euclidean_inner_product R d).
Local Notation IP := (@euclidean_inner_productP R d).
Local Notation e := (@coordinate_basis R d).
Local Notation hE := (@coordinate_basisP R d).
Local Notation mat := (@menne2012_2_6_matrix R).
Local Notation adj := euclidean_rectangular_adjoint.
Local Notation area := (nonparametric_integrand (@parametric_area_integrand R (m+n) m) (0:R_n R (m+n))).
Local Notation abs := (fun t : R^o => `|t|).

Lemma menne2012_2_6_projected_divergence_trace (D : E -> Hom E E)
    (z : grassmann_bundle R d m) :
  simplified_first_variation_integrand D z = \tr (mat (D z.1) *m mat (set_val z.2 : Hom E E)).
Proof.
pose S := (set_val z.2 : Hom E E).
have self_adjoint : is_adjoint P P (hom_as_linear S) (hom_as_linear S).
  move=> x y; rewrite !hom_as_linearE.
  exact: esym (orthogonal_projector_symmetric (projection_grassmannP z.2) x y).
rewrite /simplified_first_variation_integrand
  (inner_symmetric (hom_inner_productP IP IP hE)).
rewrite (@hom_inner_adjoint_trace R (euclidean_two_nonzero R) E E P P IP IP
  d e hE S (D z.1) (hom_as_linear S) self_adjoint).
have composition : hom_of_linear (linear_comp (hom_as_linear S) (hom_as_linear (D z.1))) = hom_comp S (D z.1).
  by apply: hom_ext=> x.
by rewrite composition -menne2012_2_6_matrix_trace menne2012_2_6_matrix_compose mxtrace_mulC.
Qed.

Theorem menne2012_2_6_vertical_weighted_divergence
    (p : Hom E X) (q : Hom E Y) (L H : Hom X Y)
    (D : E -> Hom E E) (z : grassmann_bundle R d m)
    (N : Hom X Y -> R) (F : Hom (Hom X Y) R^o) :
  mat p *m (mat p)^T = 1%:M -> mat q *m (mat q)^T = 1%:M ->
  mat p *m (mat q)^T = 0 ->
  let J := (mat p)^T + (mat q)^T *m mat L in
  let K := invmx (1%:M+(mat L)^T *m mat L) in
  mat (set_val z.2 : Hom E E) = J *m K *m J^T ->
  D z.1 = hom_comp (adj q) (hom_comp H p) ->
  is_real_norm N -> has_norm_differential N abs setT area L F ->
  area L * simplified_first_variation_integrand D z = F H.
Proof.
move=> pp qq pq J K projection derivative hN dF.
rewrite menne2012_2_6_projected_divergence_trace derivative !menne2012_2_6_matrix_compose
  menne2012_2_6_matrix_adjoint projection /J /K.
rewrite (mulmxA (mat q)^T (mat H) (mat p))
  (@menne2012_2_6_graph_vertical_trace R m n d (mat p) (mat q) (mat L) (mat H)
    (invmx (1%:M+(mat L)^T *m mat L)) pp qq pq).
exact: esym (menne2012_2_6_graph_area_differential_value H hN dF).
Qed.

Lemma menne2012_2_6_graph_projector_coordinates
    (p : Hom E X) (q : Hom E Y) (L : Hom X Y) (S : Hom E E) :
  cancel (adj p) p -> cancel (adj q) q -> (forall y, p (adj q y) = 0) ->
  let J := adj p + hom_comp (adj q) L in
  is_orthogonal_projector IP hE m S ->
  (forall y, S y = y <-> exists x, J x = y) ->
  let G := 1%:M+(mat L)^T *m mat L in
  [ /\ (mat p *m (mat p)^T = 1%:M /\ mat q *m (mat q)^T = 1%:M /\ mat p *m (mat q)^T = 0),
    (mat J)^T *m mat J = G, G \in unitmx &
    mat S = mat J *m invmx G *m (mat J)^T ].
Proof.
move=> p_section q_section perpendicular J projector range_J G.
have pp : mat p *m (mat p)^T = 1%:M.
  rewrite -menne2012_2_6_matrix_adjoint -menne2012_2_6_matrix_compose.
  have same : hom_comp p (adj p) = hom_of_linear (linear_id X).
    by apply: hom_ext=> x; rewrite hom_compE p_section hom_of_linearE.
  by rewrite same menne2012_2_6_matrix_identity.
have qq : mat q *m (mat q)^T = 1%:M.
  rewrite -menne2012_2_6_matrix_adjoint -menne2012_2_6_matrix_compose.
  have same : hom_comp q (adj q) = hom_of_linear (linear_id Y).
    by apply: hom_ext=> y; rewrite hom_compE q_section hom_of_linearE.
  by rewrite same menne2012_2_6_matrix_identity.
have pq : mat p *m (mat q)^T = 0.
  rewrite -menne2012_2_6_matrix_adjoint -menne2012_2_6_matrix_compose.
  apply/matrixP=> a b; by rewrite /menne2012_2_6_matrix !mxE hom_compE perpendicular ffunE.
have qp : mat q *m (mat p)^T = 0.
  by move: (congr1 (fun T : 'M[R]_(m,n) => T^T) pq); rewrite trmx_mul trmxK trmx0.
have pJ : cancel J p.
  move=> x; rewrite /J hom_addE hom_compE (linD (hom_linear p)) p_section perpendicular addr0.
  by [].
have chart_matrix : mat J = (mat p)^T + (mat q)^T *m mat L.
  by rewrite /J menne2012_2_6_matrix_add menne2012_2_6_matrix_compose !menne2012_2_6_matrix_adjoint.
have gram : (mat J)^T *m mat J = 1%:M+(mat L)^T *m mat L.
  have transpose (a b : 'M[R]_(d,m)) : (a+b)^T = a^T+b^T.
    by apply/matrixP=> i j; rewrite !mxE.
  rewrite chart_matrix transpose trmx_mul !trmxK !mulmxDl !mulmxDr.
  rewrite (mulmxA (mat p) (mat q)^T (mat L)) pp pq mul0mx addr0.
  by rewrite -!mulmxA qp mulmx0 add0r (mulmxA (mat q) (mat q)^T) qq mul1mx.
have invertible : (mat J)^T *m mat J \in unitmx.
  by rewrite gram unitmxE unitfE -menne2012_2_6_graph_area_gram expf_eq0
    (gt_eqF (menne2012_2_6_graph_linear_area_positive L)).
have projection := @menne2012_2_6_chart_projector_matrix R m d J p S pJ
  projector range_J invertible.
rewrite gram in projection invertible.
by split=> //; split.
Qed.

Theorem menne2012_2_6_graph_variation_integrand
    (p : Hom E X) (q : Hom E Y) (L H : Hom X Y)
    (D : E -> Hom E E) (z : grassmann_bundle R d m)
    (N : Hom X Y -> R) (F : Hom (Hom X Y) R^o) :
  cancel (adj p) p -> cancel (adj q) q -> (forall y, p (adj q y) = 0) ->
  let J := adj p + hom_comp (adj q) L in
  (forall y, (set_val z.2 : Hom E E) y = y <-> exists x, J x = y) ->
  D z.1 = hom_comp (adj q) (hom_comp H p) ->
  is_real_norm N -> has_norm_differential N abs setT area L F ->
  area L * simplified_first_variation_integrand D z = F H.
Proof.
move=> p_section q_section perpendicular J range_J derivative hN dF.
pose S := (set_val z.2 : Hom E E).
have [[pp [qq pq]] _ _ projection] := @menne2012_2_6_graph_projector_coordinates p q L S
  p_section q_section perpendicular (projection_grassmannP z.2) range_J.
have chart_matrix : mat J = (mat p)^T + (mat q)^T *m mat L.
  by rewrite /J menne2012_2_6_matrix_add menne2012_2_6_matrix_compose !menne2012_2_6_matrix_adjoint.
rewrite chart_matrix in projection.
exact: (@menne2012_2_6_vertical_weighted_divergence p q L H D z N F pp qq pq projection derivative hN dF).
Qed.

End GraphVariationWeightedTrace.
