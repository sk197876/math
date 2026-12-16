(** OpenAI (2026), Corollary 2.8. Summation over the
    annuli of a Gaussian with a polynomial loss. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import FlatExponentialPowerBound RealPower RealPowerDivision RealPowerNaturalHausdorff
  RealPowerSuccessor RealPowerContinuity RealPowerHalfNatural RealPowerExponentOrder
  RealExponentialUP RealExponentialSealed RealExponentialLaws GeometricPowerBounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianDecay.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).

(** Source for [aer_gaussian_decay]: blueprint eq:lt:polynomial-dilation.
    Bound the Gaussian by an inverse power of degree strictly
    larger than the prescribed power plus one. *)
Theorem aer_gaussian_decay (J : R) :
  0 <= J -> exists C : R, 0 < C /\
    forall t : R, 1 <= t -> E (-(t^+2/2)) * pow (2*t) J <= C/t.
Proof.
move=> jn.
pose n := Num.Def.archi_bound (J+1).
have jp : 0 < J+1 by rewrite ltr_wpDl.
have jn0 : J+1 < n%:R := archi_boundP (ltW jp).
have np := lt_trans jp jn0.
have pn : (0 < n)%N by rewrite -(@ltr0n R).
have cp := mulr_gt0 (ltr0n R 4) np.
exists ((4*n%:R)^+n); split; first exact (exprn_gt0 n cp).
move=> t t1.
have tp := lt_le_trans ltr01 t1.
have ep := divr_gt0 (exprn_gt0 2 tp) (ltr0n R 2).
have pos := mulr_gt0 (ltr0n R 2) tp.
have le : t <= 2*t by apply: ler_peMl (ltW tp) _; rewrite ler1n.
have bound := real_power_exponent_order_above_one (le_trans t1 le) (ltW jn0).
rewrite (real_power_add_exponents_positive _ _ pos)
  (real_power_one_exponent (ltW pos)) (real_power_natural_exponent n (ltW pos)) in bound.
have poly := le_trans (ler_wpM2l (real_power_nonnegative (2*t) J) le) bound.
have tail := real_exponential_negative_power_upper pn ep.
rewrite ler_pdivlMr // -mulrA.
apply: (le_trans (ler_pM (ltW (real_exponential_positive laws _))
  (mulr_ge0 (real_power_nonnegative (2*t) J) (ltW tp)) tail poly)).
rewrite -exprMn.
have eq : n%:R / (t^+2/2) * (2*t) = 4*n%:R/t by field; rewrite gt_eqF.
rewrite eq.
apply: (lerXn2r n (ltW (divr_gt0 cp tp)) (ltW cp)).
by rewrite ler_pdivrMr //; exact (ler_peMr (ltW cp) t1).
Qed.
End GaussianDecay.
