(** MK2, proof of Lemma 9.13. In the adapted graph chart,
    Simon's weighted coordinate divergence uses the derivative
    of the same area Jacobian as the vertical first variation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals topology matrix ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates RealNormUP NormDifferentialUP EuclideanLinearMaps EuclideanRectangularAdjoint
  NormDifferentialScalarProduct TraceDefinition ParametricAreaIntegrand NonparametricAreaIntegrand.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardFirstVariation.
From Simon1983 Require Import ProjectedChartDivergence WeightedCoordinateDivergence.
From Menne2012 Require Import GraphVariationCoordinates GraphVariationEnergy GraphVariationWeightedTrace.
From MK2 Require Import AreaIntegrand AreaIntegrandGraph.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonTangentTrace.
Variables (R : realType) (k l n : nat).
Local Notation E d := (R_n R d).
Local Notation mat := (@menne2012_2_6_matrix R).
Local Notation adj := euclidean_rectangular_adjoint.
Local Notation HH := (Hom (E k) (E l)).
Local Notation Phi := (@mk2_7_2_area_integrand R k l).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation tr := (@trace_Hom R (euclidean_two_nonzero R) (E k) _
  (@coordinate_basis R k) (@coordinate_basisP R k)).

Theorem mk2_9_13_comparison_tangent_trace
    (p : Hom (E n) (E k)) (q : Hom (E n) (E l))
    (L H : HH) (D : E n -> Hom (E n) (E n)) (Y : Hom (E k) (E k))
    (z : grassmann_bundle R n k) (N : HH -> R) (F : Hom HH R^o)
    (u : E k) (DJ : Hom (E k) R^o) :
  cancel (adj p) p -> cancel (adj q) q -> (forall y, p (adj q y) = 0) ->
  let J := adj p + hom_comp (adj q) L in
  (forall v, (set_val z.2 : Hom (E n) (E n)) v = v <-> exists x, J x = v) ->
  (forall v, D z.1 (J v) = J (Y v) + adj q (H v)) ->
  is_real_norm N -> has_norm_differential N abs setT Phi L F ->
  DJ u = F H ->
  tr (scalar_vector_product_linear_term (Phi L) u DJ Y) =
    simplified_first_variation_integrand D z * Phi L.
Proof.
move=> p_section q_section perpendicular J range_J diff_tangent hN dF diff_J.
pose S := (set_val z.2 : Hom (E n) (E n)).
pose G : 'M[R]_k := 1%:M+(mat L)^T *m mat L.
have [[_ [qq pq]] gram unit_G projection] :=
  @menne2012_2_6_graph_projector_coordinates R k l n p q L S
    p_section q_section perpendicular (projection_grassmannP z.2) range_J.
have left_inverse : invmx G *m ((mat J)^T *m mat J) = 1%:M.
  by rewrite gram mulVmx.
have chain : mat (D z.1) *m mat J = mat J *m mat Y + (mat q)^T *m mat H.
  rewrite -menne2012_2_6_matrix_adjoint -!menne2012_2_6_matrix_compose
    -menne2012_2_6_matrix_add.
  congr (mat _); apply: hom_ext=> v.
  by rewrite !hom_compE hom_addE !hom_compE diff_tangent.
have upper : (mat J)^T *m ((mat q)^T *m mat H) = (mat L)^T *m mat H.
  have chart_matrix : mat J = (mat p)^T + (mat q)^T *m mat L.
    by rewrite /J menne2012_2_6_matrix_add menne2012_2_6_matrix_compose !menne2012_2_6_matrix_adjoint.
  have transpose (a b : 'M[R]_(n,k)) : (a+b)^T = a^T+b^T.
    by apply/matrixP=> i j; rewrite !mxE.
  rewrite chart_matrix transpose trmx_mul !trmxK mulmxDl
    (mulmxA (mat p) (mat q)^T (mat H)) pq mul0mx add0r.
  rewrite -mulmxA (mulmxA (mat q) (mat q)^T (mat H)).
  by rewrite qq mul1mx.
have projected := @simon_7_1_projected_chart_divergence R k n (mat J)
  ((mat q)^T *m mat H) (invmx G) (mat Y) (mat S) (mat (D z.1))
  projection left_inverse chain.
rewrite upper in projected.
have same : nonparametric_integrand (@parametric_area_integrand R (k+l) k) (0:E (k+l)) = Phi.
  by apply: funext=> f; exact: mk2_7_3_area_nonparametric.
have derivative : has_norm_differential N abs setT
    (nonparametric_integrand (@parametric_area_integrand R (k+l) k) (0:E (k+l))) L F.
  by rewrite same.
have value := @menne2012_2_6_graph_area_differential_value R k l N L H F hN derivative.
rewrite same in value.
rewrite simon_7_1_trace_scalar_vector_product diff_J value
  menne2012_2_6_projected_divergence_trace projected
  menne2012_2_6_matrix_trace /G.
by ring.
Qed.

End DecayComparisonTangentTrace.
