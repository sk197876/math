(** Kolasiński, Lemma 10.13(1). Linear coordinates carry the
    comparison polynomial to the tangent and normal spaces of
    Santilli, with the same degree bound and zero first jet. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ring.
From Federer Require Import Hom Bilinear RealNormUP NormDifferentialUP NormDifferentialLinear NormOpenDomainLaws ProductInnerDifferential
  BoundedHom SymmetricForms SymmetricFormDual SymmetricFormPostcompose SymmetricFormSum
  SymmetricPolynomialEvaluation PolynomialFunctions PolynomialRepresentations PolynomialLinearComposition
  PolynomialTaylorTransform Graded GradedDegree.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonPolynomialCoordinates.
Variables (R : realType) (X Y U V : lmodType R).
Variables (NX : X -> R) (NY : Y -> R) (NU : U -> R) (NV : V -> R).
Hypotheses (hNX : is_real_norm NX) (hNY : is_real_norm NY) (hNU : is_real_norm NU) (hNV : is_real_norm NV).
Variables (a : Hom U X) (b : Hom Y V) (P : PolynomialFunction X Y).

Theorem mk2_10_13_comparison_polynomial_linear_coordinates :
  norm_bounded_linear NU NX a -> norm_bounded_linear NY NV b ->
  P 0 = 0 -> has_norm_differential NX NY setT P 0 0 ->
  exists F : PolynomialFunction U V,
    (polynomial_degree F <= polynomial_degree P)%N /\
    (forall x, F x = b (P (a x))) /\ F 0 = 0 /\ has_norm_differential NU NV setT F 0 0.
Proof.
move=> bounded_a bounded_b P0 DP.
pose count := (polynomial_degree P).+1.
pose phi j := sform_component j (polynomial_to_forms P).
pose psi j := symmetric_form_postcompose (hom_as_linear b) (S_m_dual (hom_as_linear a) (phi j)).
pose forms : S_star U V := \sum_(j < count) sform_include (psi j).
have bounds : grade_bounded (S_star_grading U V) forms count := sform_finite_sum_bound _.
pose F := polynomial_from_forms forms.
have degree : (polynomial_degree F <= polynomial_degree P)%N.
  rewrite /F (polynomial_degree_from_forms (@pchar_num R)); exact: graded_degree_le_of_bound bounds.
have evaluate x : F x = b (P (a x)).
  rewrite /F polynomial_from_formsE (symmetric_polynomial_value_bound _ bounds)
    (@polynomial_degree_representation R X Y P (a x)) -(hom_as_linearE b) linear_sum.
  apply: eq_bigr=> j _.
  by rewrite (@sform_finite_sum_component R U V count psi j (ltn_ord j)) /psi
    sform_polynomial_postcompose sform_polynomial_precompose !hom_as_linearE.
have da := @norm_differential_linear R U X NU NX hNU hNX setT 0 a (norm_full_domain_interior NU 0) bounded_a.
have at_zero : a 0 = 0 := lin0 (hom_linear a).
have DP_a : has_norm_differential NX NY setT P (a 0) 0 by rewrite at_zero.
have dPa := @norm_differential_compose_on R U X Y NU NX NY hNU hNX hNY setT setT a P 0 a 0
  (fun _ _ => Logic.I) da DP_a.
have dF := @norm_differential_postcompose_linear R U Y V NU NY NV hNU hNY hNV setT
  (fun x => P (a x)) 0 (hom_comp 0 a) b bounded_b dPa.
have zero : hom_comp b (hom_comp 0 a) = 0.
  apply: hom_ext=> x; by rewrite !hom_compE !hom_zeroE (lin0 (hom_linear b)).
have function_eq : (fun x => F x) = (fun x => b (P (a x))) := funext evaluate.
exists F; split; first exact degree.
split; first exact evaluate.
split.
  by rewrite evaluate at_zero P0 (lin0 (hom_linear b)).
change (has_norm_differential NU NV setT (fun x => F x) 0 0).
by rewrite function_eq; rewrite zero in dF.
Qed.

End ComparisonPolynomialCoordinates.
