(** Gilbarg and Trudinger (2001), §7.3, (7.18), pp. 150–151.
    Multiplication by a smooth factor acts on the actual compact test
    space and obeys the classical coordinate product identity. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm HilbertFormCompactness RealNormUP NormMetric LocalUniquenessExample
  NormDifferentialUP NormRegularity NormClassOneUP NormDifferentialLocal
  NormDifferentialScalarProduct NormDifferentialLocalAgreement
  ScalarNormalizationRegularity Distributions SmoothTestScalarMultiplier
  DistributionIteratedDerivative SymmetricMonomialTuples.
From GT2001 Require Import SobolevClassicalDerivative SobolevFirstOrderTest
  SobolevTraceGradientApproximation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakProductTest.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation ex := (@coordinate_basis R m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation Q := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU E ev hE D hD).
Local Notation diff i theta := (tv (Q (symmetric_monomial_tuple ex (gt_one_coordinate_multiindex i)) theta)).
Variables (a : X -> R^o) (Da : X -> Hom X R^o).
Hypotheses (hA : norm_class_all_orders GX GS U a)
  (hDa : is_norm_class_one_field NX NS U a Da).

Theorem gt_7_18_smooth_coefficient_test_product (theta : DT) :
  exists thetaA : DT,
    (forall x, U x -> tv thetaA x = a x*tv theta x) /\
    forall (i : 'I_m) x, U x ->
      diff i thetaA x = Da x (ex i)*tv theta x+a x*diff i theta x.
Proof.
pose thetaA := @smooth_test_scalar_multiplier R X R^o NX NS GX GS U E ev hE a hA theta.
have hValue x : U x -> tv thetaA x = a x*tv theta x.
  move=> hx.
  exact: (@smooth_test_scalar_multiplier_value R X R^o NX NS GX GS U E ev hE a hA theta x hx).
exists thetaA; split=> //.
have [K [P [_ [_ hP]]]] := @gt_7_22_smooth_test_whole_extension R m U hU theta.
move=> i x hx.
have hDtheta : has_norm_differential NX NS U (tv theta) x (P x).
  apply: (@norm_differential_restrict R X R^o NX NS setT U
    (tv theta) x (P x) (fun _ _ => Logic.I) (@hU x hx)).
  exact: (norm_class_one_differential hP (a:=x) Logic.I).
have hDA := norm_class_one_differential hDa (a:=x) hx.
have hProduct := @norm_differential_scalar_product R X R^o NX NS GX GS U a (tv theta) x (Da x) (P x)
  hDA hDtheta.
have hAgree := @norm_differential_domain_agreement R X R^o NX NS GX U
  (fun t => a t*:tv theta t) (tv thetaA) x
  (scalar_vector_product_linear_term (a x) (tv theta x) (Da x) (P x))
  (fun t ht => esym (@hValue t ht)) hProduct.
rewrite (@gt_7_22_first_test_derivative R m U hU thetaA i x _ hx hAgree)
  (@gt_7_22_first_test_derivative R m U hU theta i x _ hx hDtheta).
rewrite /scalar_vector_product_linear_term hom_addE hom_scaleE hom_compE.
by [].
Qed.
End WeakProductTest.
