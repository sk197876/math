(** OpenAI (2026), Corollary 2.8. The polynomial growth
    bound for moments on the parameter balls. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealPower RealPowerDivision RealPowerNaturalHausdorff
  RealPowerSuccessor RealPowerContinuity RealPowerHalfNatural RealPowerExponentOrder
  RealExponentialUP RealExponentialSealed RealExponentialLaws GeometricPowerBounds.
From OpenAI2026aer Require Import DilationRoot DilationWidth.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PolynomialMoment.
Variables (R : realType) (m : nat) (D J d s : R).
Local Notation pow := (@real_power R).
Local Notation err := (aer_dilation_error D J d).
Hypotheses (Dn : 0 <= D) (jn : 0 <= J) (dn : 0 <= d) (sp : 0 < s).
Variables (t p B : R).
Hypotheses (ht : 1 <= t) (pp : 0 < p).
Local Notation growth := ((1+J)* p+m%:R).

(** Source for [aer_polynomial_width]: blueprint eq:lt:polynomial-dilation.
    The same power of t suffices for the square root and all
    the smaller positive exponents in the support estimate. *)
Lemma aer_polynomial_width (beta : R) :
  0 < beta -> beta <= 1 ->
  B*(t*s)*pow (err t) beta <= (`|B|*s*pow (D*d) beta)*pow t (1+J).
Proof.
move=> bp b1.
have tp := lt_le_trans ltr01 ht.
have tn := ltW tp.
have j1 := real_power_exponent_order_above_one ht jn.
rewrite real_power_zero_exponent in j1.
have j0 := le_trans ler01 j1.
have ge := real_power_exponent_order_above_one j1 b1.
rewrite (real_power_one_exponent j0) in ge.
have eq : err t = D*d*pow t J by rewrite /err /aer_dilation_error mulrAC.
rewrite eq (real_power_product _ (mulr_ge0 Dn dn) j0)
  (real_power_add_exponents_positive _ _ tp) (real_power_one_exponent tn).
apply: (le_trans (ler_wpM2r (mulr_ge0 (real_power_nonnegative _ _) (real_power_nonnegative _ _))
  (ler_wpM2r (ltW (mulr_gt0 tp sp)) (ler_norm B)))).
apply: (le_trans (ler_wpM2l (mulr_ge0 (normr_ge0 B) (ltW (mulr_gt0 tp sp)))
  (ler_wpM2l (real_power_nonnegative _ _) ge))).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_polynomial_sqrt]: blueprint eq:lt:polynomial-dilation.
    Isolate the original scale and the original defect. *)
Lemma aer_polynomial_sqrt :
  B*(t*s)*Num.sqrt (err t) <= (`|B|*s*Num.sqrt (D*d))*pow t (1+J).
Proof.
have hp : 0 < (1:R)/2 by rewrite divr_gt0.
have le : (1:R)/2 <= 1 by rewrite ler_pdivrMr // mul1r ler1n.
have eq x (xn : 0 <= x) : pow x (1/2) = Num.sqrt x.
  case: (eqVneq x 0)=> [->|ne].
  - by rewrite real_power_zero_base ?sqrtr0 // gt_eqF.
  by rewrite real_power_positive_square_root // lt_neqAle eq_sym ne xn.
by rewrite -(eq _ (mulr_ge0 Dn dn)) -(eq _ (aer_dilation_error_nonnegative J Dn dn t));
  exact (aer_polynomial_width hp le).
Qed.
(** Source for [aer_polynomial_order]: blueprint eq:lt:polynomial-dilation.
    The exponent includes the volume factor of a dilated ball. *)
Lemma aer_polynomial_order : 0 < growth.
Proof.
have pos : 0 < 1+J by rewrite ltr_wpDr.
by apply: (lt_le_trans (mulr_gt0 pos pp)); rewrite lerDl ler0n.
Qed.

(** Source for [aer_polynomial_moment]: blueprint eq:lt:polynomial-dilation.
    The ratio of radii occurs with power m+(1+J)p. The loss is
    independent of the last admissible scale. *)
Theorem aer_polynomial_moment (w : R) :
  0 <= w ->
  pow (((t*s)^+m)^-1*w) p^-1 <= B*(t*s)*Num.sqrt (err t) ->
  w <= pow (`|B|*s*Num.sqrt (D*d)) p * pow t growth * s^+m.
Proof.
move=> wn bound.
have tp := lt_le_trans ltr01 ht.
have rp := exprn_gt0 m (mulr_gt0 tp sp).
have ip : 0 <= ((t*s)^+m)^-1 by rewrite invr_ge0 ltW.
have hi := aer_moment_power (mulr_ge0 ip wn) pp (le_trans bound aer_polynomial_sqrt).
have bn := mulr_ge0 (mulr_ge0 (normr_ge0 B) (ltW sp)) (sqrtr_ge0 (D*d)).
have ep : 0 < 1+J by rewrite ltr_wpDr.
rewrite (real_power_product _ bn (real_power_nonnegative _ _))
  (real_power_positive_iterate (ltW tp) ep pp) [(_)^-1*w]mulrC ler_pdivrMr // in hi.
apply: (le_trans hi).
by rewrite (real_power_add_exponents_positive _ _ tp)
  (real_power_natural_exponent m (ltW tp)) exprMn !mulrA.
Qed.
End PolynomialMoment.
