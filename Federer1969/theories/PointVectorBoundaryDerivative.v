(** Federer (1969), 4.1.7, p.356,
    supporting the planar example in 4.1.31,
    p.390: the boundary of the actual
    point one-vector is the negative distributional
    directional derivative of its unit Dirac.
    Evaluate only the preceding actual scalar
    differential and compact-test derivative laws. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormClassOneUP NormDifferentialDirectional
  NormDifferentialFiniteCalculus NormClassOneLinearPostcompose NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading ExteriorPowers AlternatingForms AlternatingZero AlternatingPairing
  CurrentCoefficientNorms CurrentSpaces CurrentEvaluation CurrentPointEvaluation
  CurrentBoundary CurrentDirectionalDerivative CurrentTestExteriorDerivative
  CurrentFullScalarTestDifferential CurrentZeroCovectorMaps CurrentDirac
  PointMultivectorCurrentSealed SmoothTestSpaces SmoothGlobalFirstDifferential
  SmoothFunctionSpaceUP SmoothFunctionDerivativesUP TestDirectionalDifferentialValue.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

(** Source for [point_vector_boundary_directional]:
    boundary(delta_c wedge v)=-D_v delta_c
    on the original whole-space current spaces.
    No selected derivative value or finite
    mass of the boundary is assumed.
    See Federer 4.1.7, p. 356. *)
Theorem point_vector_boundary_directional (R : realType) (h2 : (1+1:R)!=0)
    n (c v : R_n R n) :
  let U := fun _ : R_n R n => True in
  let hU := fun (x : R_n R n) (_ : True) => norm_full_domain_interior
    (inner_norm (@euclidean_inner_productP R n)) x in
  @current_boundary R h2 n 0%N U hU
    (@PointMultivectorCurrent.value R h2 n 1%N U hU c Logic.I
      (exterior_first_inclusion (R_n R n) v))=
  -@current_directional_derivative R h2 n 0%N U hU v
    (@dirac_current R h2 n U hU c).
Proof.
move=> U hU.
pose X := R_n R n.
pose Y := A_m X R^o 0%N.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose NY := @current_form_comass R h2 n 0%N.
pose hNY := @current_form_comass_real_norm R h2 n 0%N.
pose NS := fun x : R^o => `|x|.
pose hNS := @scalar_absolute_value_norm R.
pose E := @current_smooth_space R h2 n U hU 0%N.
pose ev := @current_smooth_value R h2 n U hU 0%N.
pose hE := @current_smooth_space_laws R h2 n U hU 0%N.
pose dE := @current_smooth_derivatives R h2 n U hU 0%N.
pose hdE := @current_smooth_derivative_laws R h2 n U hU 0%N.
apply: (@current_values_extensional R h2 n 0%N U hU)=> phi.
pose p := smooth_test_inclusion hE phi.
pose L := @smooth_global_first_differential R X Y NX NY hNX hNY E dE p.
have hL := @smooth_global_first_differential_class_one R X Y NX NY hNX hNY
  E ev hE dE hdE p.
pose coefficient := @current_zero_form_coefficient R n.
have hPost := @norm_differential_postcompose R X Y R^o NX NY NS hNX U
  (ev p) c (L c) coefficient (norm_class_one_differential hL Logic.I)
  (@current_zero_form_coefficient_bounded R h2 n).
have [A [hA hPair]] := @current_full_scalar_test_differential R h2 n phi.
have hSame : A c=hom_comp coefficient (L c).
  exact: (@norm_differential_unique R X R^o NX NS hNX hNS U
    (fun x => zero_form_value (@current_test_value R h2 n U hU 0%N phi x)) c
    (A c) (hom_comp coefficient (L c))
    (norm_class_one_differential hA Logic.I) hPost).
have hDirection := @test_directional_derivative_actual_differential R X Y NX NY
  hNX hNY U hU E ev hE dE hdE phi c (L c) Logic.I
  (norm_class_one_differential hL Logic.I) v.
change (@current_test_value R h2 n U hU 0%N
  (@current_test_directional_derivative R h2 n 0%N U hU v phi) c=L c v) in hDirection.
rewrite current_boundary_evaluation
  (@PointMultivectorCurrent.laws R h2 n 1%N U hU c Logic.I
    (exterior_first_inclusion X v) (@current_test_exterior_derivative R h2 n 0%N U hU phi))
  (hPair c v) current_value_negate current_directional_derivative_evaluation
  opprK dirac_current_evaluation hDirection hSame hom_compE.
reflexivity.
Qed.
