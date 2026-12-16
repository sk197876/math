(** Menne (2012), 2.6, p. 13. The differentiated graph Jacobian
    is the derivative of the positive square root of the Gram
    determinant along the variation. This uses the actual
    real-source differential. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals poly matrix ring.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormDifferentialLocal NormDifferentialArithmetic
  NormHigherCurveDerivativeUP NormOpenDomainLaws NormedPrimitiveCell PolynomialCoefficientUniqueness
  ScalarCoefficientLinearAlgebra ScalarPolynomialCoefficientCalculus
  ScalarHornerDifferential ScalarSquareRootDifferential.
From Menne2012 Require Import GraphVariationDeterminant.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GraphVariationAreaDerivative.
Variables (R : realType) (n : nat).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation linear_term := (@scalar_coefficient_linear_map R R^o).

Lemma menne2012_2_6_horner_differential_at_zero (p : {poly R}) :
  has_norm_differential abs abs setT (fun t => p.[t]) 0 (linear_term p`_1).
Proof.
have values (s : seq R) t : @coefficient_polynomial_value R R^o s t = horner_rec s t.
  elim: s=> [|a s IH] //.
  change (a+t*@coefficient_polynomial_value R R^o s t = horner_rec s t*t+a).
  by rewrite IH addrC mulrC.
have at_zero s : @coefficient_polynomial_value R R^o (scalar_polynomial_derivative_coefficients s) 0 = nth 0 s 1.
  case: s=> [|a s] //.
  rewrite scalar_polynomial_derivative_step mul0r addr0.
  case: s=> [|b s] //.
  by rewrite /coefficient_polynomial_value /= scale0r addr0.
have diff := @scalar_horner_polynomial_differential R p setT 0 (norm_full_domain_interior abs 0).
rewrite at_zero in diff.
exact: (@norm_differential_domain_agreement R R^o R^o abs abs hAbs setT _ _ 0 _
  (fun t _ => values p t) diff).
Qed.

Variables (A B D : 'M[R]_n).
Local Notation Q := (menne2012_2_6_matrix_polynomial A B D).
Local Notation P := (\det Q).

Theorem menne2012_2_6_sqrt_gram_differential :
  (forall t : R, 0 < P.[t]) ->
  has_norm_differential abs abs setT (fun t => Num.sqrt P.[t]) 0
    (linear_term ((Num.sqrt (\det A)/2)*\tr (invmx A *m B))).
Proof.
move=> positive.
have evaluate_zero : P.[0] = \det A.
  rewrite -horner_evalE -det_map_mx; congr (\det _).
  apply/matrixP=> i j.
  rewrite mxE.
  change ((Q i j).[0] = A i j).
  rewrite /menne2012_2_6_matrix_polynomial !mxE.
  by rewrite horner_coef0 !coefD !coef0M coefX ?coefXn /= !mul0r !addr0 coefC.
have det_pos : 0 < \det A by rewrite -evaluate_zero.
have unit_A : A \in unitmx by rewrite unitmxE unitfE gt_eqF.
have derivative := menne2012_2_6_horner_differential_at_zero P.
rewrite (@menne2012_2_6_determinant_linear_coefficient R n A B D unit_A) in derivative.
have root_derivative := scalar_square_root_differential (positive 0).
have chain := @norm_curve_chain_on_domain R R^o abs hAbs setT (fun t : R => 0 < t)
  (fun t => P.[t]) Num.sqrt 0 ((\det A)*\tr (invmx A*m B))
  ((2*Num.sqrt P.[0])^-1) (fun t _ => positive t) derivative root_derivative.
have root_pos : 0 < Num.sqrt (\det A) by rewrite sqrtr_gt0.
have coefficient : ((\det A)*\tr (invmx A*m B))*(2*Num.sqrt (\det A))^-1 =
    (Num.sqrt (\det A)/2)*\tr (invmx A*m B).
  rewrite -{1}(sqr_sqrtr (ltW det_pos)).
  by field; rewrite gt_eqF.
change (has_norm_differential abs abs setT (fun t => Num.sqrt P.[t]) 0
  (linear_term (((\det A)*\tr (invmx A*m B))*(2*Num.sqrt P.[0])^-1))) in chain.
by rewrite evaluate_zero coefficient in chain.
Qed.

End GraphVariationAreaDerivative.
