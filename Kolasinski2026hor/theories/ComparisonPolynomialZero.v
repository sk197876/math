(** Kolasiński, Lemma 10.16(a), integral alternative. A polynomial
    whose restriction to the unit ball vanishes is zero. This
    gives the definiteness of the integral norm on polynomials. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ring.
From Federer Require Import RealNormUP NormLittleOPower SymmetricForms SymmetricFormSum
  HomogeneousPolynomialFunctions PolynomialFunctions PolynomialRepresentations VectorPolynomialLittleOUniqueness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonPolynomialZero.
Variables (R : realType) (V W : lmodType R) (NV : V -> R) (NW : W -> R).
Hypotheses (norm_V : is_real_norm NV) (norm_W : is_real_norm NW).

Lemma mk2_10_16_polynomial_zero_on_unit_ball (P : PolynomialFunction V W) :
  (forall x, NV x < 1 -> P x = 0) -> P = 0.
Proof.
move=> vanishes; apply: polynomial_function_ext=> x.
pose m := (polynomial_degree P).+1.
pose coefficients i := sform_polynomial_value (sform_component i (polynomial_to_forms P)) x.
have at_scalar t : P (t *: x) = \sum_(i<m) t^+i *: coefficients i.
  rewrite polynomial_degree_representation.
  by apply: eq_bigr=> i _; rewrite /coefficients sform_polynomial_scale_argument.
have small : norm_little_o_power NW (fun t => \sum_(i<m) t^+i *: coefficients i) (polynomial_degree P).
  move=> e e0.
  have size0 : 0 <= NV x := real_seminorm_nonnegative norm_V.1 x.
  have denom0 : 0 < 1+NV x.
    apply: lt_le_trans ltr01 _.
    by rewrite lerDl.
  exists (1+NV x)^-1; split; first by rewrite invr_gt0.
  move=> t /andP[_ within].
  have zero_t : P (t *: x) = 0.
    apply: vanishes; rewrite (real_seminorm_scale norm_V.1).
    apply: le_lt_trans (@ler_wpM2r R (NV x) size0 _ _ (ltW within)) _.
    have inv0 : 0 < (1+NV x)^-1 by rewrite invr_gt0.
    have strict : (1+NV x)^-1*NV x < (1+NV x)^-1*(1+NV x).
      by rewrite (ltr_pM2l inv0) addrC ltrDl.
    by rewrite mulVf ?gt_eqF in strict.
  rewrite -at_scalar zero_t (real_seminorm_zero norm_W.1).
  exact: mulr_ge0 (ltW e0) (exprn_ge0 _ (normr_ge0 t)).
have zero := @finite_power_little_o_coefficients_zero R W NW norm_W (polynomial_degree P) m
  coefficients (leqnn m) small.
have value := at_scalar (1:R); rewrite scale1r in value.
rewrite value; change (\sum_(i<m) 1^+i *: coefficients i = 0).
by apply: big1=> i _; rewrite (zero i (ltn_ord i)) scaler0.
Qed.

End ComparisonPolynomialZero.
