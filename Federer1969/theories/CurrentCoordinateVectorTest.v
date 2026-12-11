(** Federer (1969), 5.2.8(1), p. 544: apply the boundary
    identity to a scalar test times a coordinate vector. Its
    divergence is the corresponding scalar partial derivative,
    by the coordinate formula of 4.1.6, p. 354. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions classical_sets reals.
From Federer Require Import Hom Bilinear GradedComponents RealNormUP NormDifferentialUP NormOpenDomainLaws
  NormDifferentialDirectional NormDifferentialFiniteCalculus NormClassOneUP
  NormHigherCurveDerivativeUP InnerNorm HilbertFormCompactness GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanCoordinateForms ExteriorGrading ExteriorPowers AlternatingForms
  AlternatingZero AlternatingSum AlternatingPairing AlternatingProduct ScalarCoefficients
  ComassWedgeSymmetry OneCovectorInterior
  ExteriorFirstPairingTuple CurrentDiracDensity CurrentPositiveInteriorPairing
  CurrentScalarFormProduct CurrentCoefficientNorms CurrentSpaces CurrentZeroCovectorMaps
  CurrentVectorSpaces CurrentComplementaryVectorTests CurrentScalarTestMaps Distributions
  SmoothTestEvaluation TestTargetOperator DivergenceUP DivergenceSealed DivergenceDerivative
  DivergenceCoordinates CurrentVectorTestDivergence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section CurrentCoordinateVectorTest.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation Full := (fun _ : X => True).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hFull := (fun x (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation hNS := (@scalar_absolute_value_norm R).
Local Notation Y := (exterior_power X 1).
Local Notation NY := (@current_vector_mass R h2 n 1).
Local Notation hNY := (@current_vector_mass_real_norm R h2 n 1).
Local Notation F := (@distribution_smooth_space R X R^o NX NS hNX hNS Full hFull).
Local Notation fv := (@distribution_smooth_value R X R^o NX NS hNX hNS Full hFull).
Local Notation hF := (@distribution_smooth_laws R X R^o NX NS hNX hNS Full hFull).
Local Notation E := (@current_vector_smooth_space R h2 n Full hFull 1).
Local Notation ev := (@current_vector_smooth_value R h2 n Full hFull 1).
Local Notation hE := (@current_vector_smooth_space_laws R h2 n Full hFull 1).
Local Notation TE := (@current_test_space R h2 n Full hFull 0).
Local Notation theta := (@current_test_value R h2 n Full hFull 0).
Local Notation vector_value p := (@current_vector_test_value R h2 n Full hFull p).
Local Notation basis i := (@coordinate_basis R n i).
Local Notation axis i := (exterior_first_inclusion X (basis i)).
Local Notation L i := (@scalar_coefficient_linear_map R Y (axis i)).

(** The map t ↦ t e_i is bounded in the vector mass norm,
    supporting the test in Federer 5.2.8(1), p. 544. *)
Local Lemma coordinate_vector_map_bounded i : norm_bounded_linear NS NY (L i).
Proof.
exists (NY (axis i)); split; first exact: (real_seminorm_nonnegative hNY.1).
move=>t; change (NY (t *: axis i) <= NY (axis i) * `|t|).
by rewrite (real_seminorm_scale hNY.1) mulrC.
Qed.

(** Source for [current_coordinate_vector_test]: the compact test
    θ e_i for the boundary calculation in Federer 5.2.8(1),
    p. 544, with the test topology of 4.1.7, pp. 355–356. *)
Definition current_coordinate_vector_test i (phi : TE) :
    @current_vector_test_space R h2 n Full hFull 1 :=
  @test_target_operator R X R^o Y NX NS NY hNX hNS hNY Full
    F E fv ev hF hE (L i) (coordinate_vector_map_bounded i)
    (@current_scalar_test_coefficients R h2 n Full hFull phi).

(** Source for [current_coordinate_vector_test_value]: at each
    point the test is θ(x) e_i, Federer 5.2.8(1), p. 544. *)
Lemma current_coordinate_vector_test_value i (phi : TE) x :
  vector_value 1 (current_coordinate_vector_test i phi) x =
  (zero_form_value (theta phi x) : R) *: axis i.
Proof.
rewrite /current_coordinate_vector_test.
change (smooth_test_value hE
  (@test_target_operator R X R^o Y NX NS NY hNX hNS hNY Full
    F E fv ev hF hE (L i) (coordinate_vector_map_bounded i)
    (@current_scalar_test_coefficients R h2 n Full hFull phi)) x = (zero_form_value (theta phi x) : R) *: axis i).
by rewrite test_target_operator_value // current_scalar_test_coefficients_values.
Qed.

(** Pairing an exterior zero-vector with the scalar unit recovers
    its coefficient, by Federer 1.4.1, p. 17. *)
Local Lemma zeroth_pairing_unit (z : exterior_power X 0) :
  pairing z (zero_form X (1:R^o)) = exterior_zeroth_inverse X z.
Proof.
rewrite -{1}(exterior_zeroth_inverseK z).
have hScale c : exterior_zeroth_inclusion X c =
    (c:R) *: current_scalar_multivector_unit R n.
  rewrite /current_scalar_multivector_unit -linearZ.
  congr (exterior_zeroth_inclusion X _).
  change (c = c * 1).
  exact: esym (mulr1 c).
rewrite hScale (Bilinear.linZ ((@pairing_bilinear R X R^o 0).1 _))
  current_scalar_multivector_unit_pairing zero_formK.
exact: mulr1.
Qed.

(** Contraction of a one-vector by a one-form is their pairing,
    by Federer 1.5.1, pp. 21–22. *)
Local Lemma contraction_coordinate_scalar (v : X) (alpha : A_m X R^o 1) :
  positive_one_covector_interior h2 (exterior_first_inclusion X v) alpha =
  exterior_zeroth_inclusion X (alpha [tuple v]).
Proof.
apply: (can_inj (@exterior_zeroth_inverseK R X)).
rewrite exterior_zeroth_inclusionK -zeroth_pairing_unit current_positive_interior_pairing.
have hWedge := @current_form_wedge_zero_scalar R h2 X 1 alpha 1.
rewrite scale1r in hWedge.
have hForm := congr1 (@form_include R X R^o 1) hWedge.
rewrite form_reindex_include in hForm.
rewrite hForm.
exact: exterior_first_pairing_tuple.
Qed.

(** Source for [current_coordinate_vector_test_divergence]:
    div(θ e_i) = D_i θ as a zero-vector, from Federer 4.1.6,
    p. 354, in the annular argument of 5.2.8(1), p. 544. *)
Theorem current_coordinate_vector_test_divergence i (phi : TE) (D : X -> Hom X R^o) :
  is_norm_class_one_field NX NS Full (fun x => zero_form_value (theta phi x)) D ->
  forall x,
    vector_value 0 (@current_vector_test_divergence R h2 n 0 Full hFull
      (current_coordinate_vector_test i phi)) x =
    exterior_zeroth_inclusion X (D x (basis i)).
Proof.
move=>hD x.
have [M [hM hDiv]] := @current_vector_test_divergence_actual R h2 n 0 Full hFull
  (current_coordinate_vector_test i phi) x Logic.I.
have hComp := @norm_differential_postcompose R X R^o Y NX NS NY hNX Full
  (fun y => zero_form_value (theta phi y)) x (D x) (L i)
  (norm_class_one_differential hD Logic.I) (coordinate_vector_map_bounded i).
have hEq : vector_value 1 (current_coordinate_vector_test i phi) =
    fun y => L i (zero_form_value (theta phi y)).
  by apply: funext=>y; rewrite current_coordinate_vector_test_value.
rewrite -hEq in hComp.
have hSame := norm_differential_unique hNX hNY hM hComp.
rewrite hSame in hDiv.
rewrite (divergence_value_unique hDiv (@Divergence.laws R h2 n 0 _)) divergence_coordinate_formula.
rewrite (bigD1 i) //=.
have hTerm j :
    positive_one_covector_interior h2 ((L i) (D x (basis j))) (euclidean_coordinate_form j) =
    (D x (basis j) : R) *: exterior_zeroth_inclusion X
      (if j == i then 1 else 0).
  change (positive_one_covector_interior h2 ((D x (basis j) : R) *: axis i)
    (euclidean_coordinate_form j) = (D x (basis j) : R) *:
    exterior_zeroth_inclusion X (if j == i then 1 else 0)).
  rewrite (Bilinear.linZ ((@positive_one_covector_interior_bilinear R h2 X 0).1 _)).
  by rewrite contraction_coordinate_scalar euclidean_coordinate_form_dual.
have hThis : (D x (basis i) : R) *: exterior_zeroth_inclusion X 1 =
    exterior_zeroth_inclusion X (D x (basis i)).
  rewrite -linearZ; congr (exterior_zeroth_inclusion X _).
  change ((D x (basis i) : R) * 1 = D x (basis i)).
  exact: mulr1.
rewrite hTerm eqxx hThis.
have -> : \sum_(j < n | j != i) positive_one_covector_interior h2
      (hom_comp (L i) (D x) (basis j)) (euclidean_coordinate_form j) = 0.
  by apply: big1=>j hj; rewrite ?hom_compE hTerm (negbTE hj) linear0 scaler0.
exact: addr0.
Qed.
End CurrentCoordinateVectorTest.
