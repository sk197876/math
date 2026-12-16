(** OpenAI (2026), Section 8, blueprint in:new-variables.
    The two logarithmic estimates for the bootstrap argument. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import InwardBootstrap.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section HeightScale.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
(** Source for [aer_height_scale_upper]: blueprint in:new-variables,
    eq:in:smallness. The two upper bounds there give a fourth
    power of the radius in the height estimate. *)
Lemma aer_height_scale_upper (H d r A B : R) :
  0 < r -> 0 <= A -> 0 <= d -> d <= B*r -> H/r^+2 <= A*d^+2 ->
  H <= A*B^+2*r^+4.
Proof.
move=> r0 a0 d0 dr high.
have r2 := exprn_gt0 2 r0.
have le := ler_wpM2l a0 (lerXn2r 2 d0 (le_trans d0 dr) dr).
move: high; rewrite ler_pdivrMr // => high.
apply: (le_trans high (le_trans (ler_wpM2r (ltW r2) le) _)).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_height_scale_log]: blueprint in:new-variables,
    eq:in:exponentialerror. *)
Lemma aer_height_scale_log (H : R -> R) (s K : R) :
  0 < H s -> 0 < K -> H s <= K*(E (-s))^+4 ->
  2*s-L K <= aer_inward_log H s.
Proof.
move=> h0 k0 high.
have r0 := real_exponential_positive laws (-s).
have bound : L (H s) <= L (K*(E (-s))^+4).
  by rewrite real_logarithm_order ?mulr_gt0 ?exprn_gt0.
have same : (E (-s))^+4 = E (-4*s).
  by rewrite [in RHS](_ : -4*s = -s + -s + -s + -s) ?(real_exponential_add laws) //; ring.
rewrite same real_logarithm_product ?(real_exponential_positive laws) //
  (real_logarithm_exponential laws) in bound.
by rewrite /aer_inward_log; lra.
Qed.

(** Source for [aer_height_scale_power]: blueprint in:new-variables,
    eq:in:smallness and eq:in:exponentialerror. A lower bound
    involving the Jth power of d converts the exponent alpha to
    alpha divided by J. *)
Lemma aer_height_scale_power (H : R -> R) (s d J alpha B : R) :
  0 < H s -> 0 <= d -> 0 < J -> 0 < alpha -> 0 <= B ->
  real_power d J <= B*(H s/(E (-s))^+2) ->
  real_power d alpha <= real_power B (alpha/J) * E (-(alpha/J*aer_inward_log H s)).
Proof.
move=> h0 d0 j0 a0 b0 low.
have c0 := divr_gt0 a0 j0.
have hi := real_power_monotone (real_power_nonnegative _ _) low c0.
have r2 := exprn_gt0 2 (real_exponential_positive laws (-s)).
have pos := divr_gt0 h0 r2.
have same : J*(alpha/J) = alpha by rewrite mulrC divfK ?gt_eqF.
rewrite (real_power_positive_iterate d0 j0 c0) same
  (real_power_product _ b0 (ltW pos)) (real_power_positive_base _ pos) in hi.
rewrite (@aer_inward_logE R H s h0) real_logarithm_ratio //.
by rewrite real_logarithm_ratio // -opprB mulrN in hi.
Qed.
End HeightScale.
