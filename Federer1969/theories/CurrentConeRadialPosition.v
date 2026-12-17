(** Federer (1969), 4.3.14, p. 453. On the unit sphere the
    radial gradient agrees with the position vector. The original
    smooth multivector product therefore represents the displayed
    wedge on a current carried by that sphere. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormRegularity NormRegularityOperations
  NormFiniteLinearBound InnerNorm InnerNormalization HilbertFormCompactness GradedComponents ExteriorPowers ExteriorGrading
  AlternatingForms AlternatingSum HomogeneousSum AlternatingPairing
  CurrentSpaces CurrentCoefficientNorms CurrentVectorSpaces SmoothFunctionSpaceUP
  CurrentVectorProduct CurrentVectorFormInterior CurrentTestVectorInterior
  CurrentVectorInteriorSupport CurrentSupportGeometry CurrentSupportExtensionality TestDualOperatorSupport
  CurrentInteriorPairing.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConeRadialPosition.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation U := (@setT X).
Local Notation hU := (fun (x : X) (_ : True) => norm_full_domain_interior N x).
Local Notation C j := (@current_space R h2 n U hU j).
Local Notation DT j := (@current_test_space R h2 n U hU j).
Local Notation spt j := (@current_support R h2 n U hU j).
Local Notation tv j := (@current_test_value R h2 n U hU j).
Local Notation E := (@current_vector_smooth_space R h2 n U hU 1%N).
Local Notation ev := (@current_vector_smooth_value R h2 n U hU 1%N).
Local Notation hE := (@current_vector_smooth_space_laws R h2 n U hU 1%N).
Local Notation M := (@current_vector_mass R h2 n 1%N).
Local Notation hM := (@current_vector_mass_real_norm R h2 n 1%N).

Local Lemma current_cone_position_smooth_exists :
  exists F : E, forall x, U x -> ev F x = exterior_first_inclusion X x.
Proof.
pose J := hom_of_linear (exterior_first_inclusion X).
have hJ := @norm_finite_linear_bounded R X (exterior_power X 1%N) N M hN hM n
  (@coordinate_basis R n) (@coordinate_basisP R n) J.
have hClass : norm_class_all_orders hN hM U (exterior_first_inclusion X).
  move=> j; exact: (@norm_class_linear R X (exterior_power X 1%N) N M hN hM U J j hU hJ).
exact: (smooth_function_evaluation_surjective hE hClass).
Qed.

(** Federer (1969), 4.1.7, p. 355, the smooth positional vector
    field, and 1.7.1, p. 28, normalization. On the sphere it is
    exactly the field in the wedge in 4.3.14, p. 453. *)
Definition current_cone_position : E := projT1 (cid current_cone_position_smooth_exists).

Lemma current_cone_position_values x :
  ev current_cone_position x = exterior_first_inclusion X x.
Proof. exact: ((projT2 (cid current_cone_position_smooth_exists)) x Logic.I). Qed.

Lemma current_cone_position_unit_gradient x : N x = 1 ->
  ev current_cone_position x =
    exterior_first_inclusion X (inner_normalize (@euclidean_inner_productP R n) x).
Proof. by move=> hx; rewrite current_cone_position_values /inner_normalize hx invr1 scale1r. Qed.

Variable k : nat.
Local Notation d := (1+k)%N.
Local Notation I := (@current_test_vector_interior R h2 n 1%N k U hU current_cone_position).

(** Federer (1969), 4.1.7, pp. 355–356, the original wedge action.
    Its support is contained in the support of the input current. *)
Definition current_cone_position_product := @current_vector_product R h2 n 1%N k U hU current_cone_position.

Lemma current_cone_position_product_support (Q : C k) :
  spt d (current_cone_position_product Q) `<=` spt k Q.
Proof.
apply: (@test_dual_operator_support_subset R X
  (A_m X R^o d) (A_m X R^o k) N hN U (DT d) (DT k) (tv d) (tv k) I
  (@current_value R h2 n U hU k Q) (@current_value R h2 n U hU d (current_cone_position_product Q))).
- exact: current_vector_product_evaluation.
exact: current_test_vector_interior_support.
Qed.
End CurrentConeRadialPosition.
