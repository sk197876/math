(** OpenAI (2026), proof of Proposition 4.3.
    The number of thresholds in the grid and the cost
    of summing over the test scales. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Rates.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).

Local Lemma growth (r : R) : 0 <= r -> r <= 1 -> E (r/2) <= 1+r.
Proof.
move=> rp r1.
rewrite -(ler_pM2r (real_exponential_positive laws (-(r/2))))
  -(real_exponential_add laws) subrr (real_exponential_zero laws).
apply: (le_trans _ (ler_wpM2l (ltac:(by lra) : 0 <= 1+r)
  (real_exponential_tangent laws (-(r/2))))).
by nra.
Qed.

(** Source for [aer_contact_threshold_grid]: blueprint
    eq:ct:threshold-probability. With J equal to the
    logarithm of the large parameter, the grid accommodates
    a charge of order J to the power minus thirteen and an
    error exponentially small in the square of J. *)
Theorem aer_contact_threshold_grid (J : R) : 8 <= J ->
    exists d : R, exists N : nat,
      2*(J^+15)^-1 < d /\ N%:R*d <= 1 /\
      1 <= (1+(J^+13)^-1)^+N*E (-(J^+2/16)).
Proof.
move=> j8.
have jp : 0 < J by lra.
have j1 : 1 <= J by lra.
pose H := J^+15.
have large : 8 <= H.
  rewrite /H exprS; apply: (le_trans j8).
  exact (ler_peMr (ltW jp) (exprn_ege1 14 j1)).
have hp : 0 < H by lra.
pose N := Num.truncn (H/4).
have q0 : 0 <= H/4 by lra.
have /andP[lo hi] := truncn_itv q0.
have up : N%:R <= H/4 := lo.
have above : H/4 < N%:R+1 by rewrite natr1.
have low : H/8 <= N%:R by lra.
exists (4/H),N; split.
- have inv : 0 < H^-1 by rewrite invr_gt0.
  by rewrite -/H (ltr_pM2r inv); lra.
split; first by rewrite mulrA ler_pdivrMr //; lra.
pose r := (J^+13)^-1.
have rp : 0 < r by rewrite /r invr_gt0 exprn_gt0.
have r1 : r <= 1 by rewrite /r invf_le1 ?exprn_gt0 // exprn_ege1.
have cmp := lerXn2r N (ltW (real_exponential_positive laws _))
  (ltac:(by lra) : 0 <= 1+r) (growth (ltW rp) r1).
rewrite -real_exponential_natural_multiple in cmp.
apply: (le_trans _ (ler_wpM2r (ltW (real_exponential_positive laws _)) cmp)).
rewrite -(real_exponential_add laws) -[leLHS](real_exponential_zero laws)
  real_exponential_order.
have p : 0 <= r/2 by lra.
have eq : H/8*(r/2) = J^+2/16.
  have eqH : H = J^+2*J^+13 by rewrite -exprD.
  rewrite eqH /r.
  by field; rewrite ?(gt_eqF (exprn_gt0 13 jp)) ?(gt_eqF jp).
have le := ler_wpM2r p low.
rewrite eq in le; rewrite subr_ge0; exact le.
Qed.

Local Lemma error (J : R) : 224 <= J ->
    E J * E (-(J^+2/16)) <= (J^+13)^-1.
Proof.
move=> j224; have jp : 0 < J by lra.
have le : J+ -(J^+2/16) <= -(13%:R*J).
  by have := ler_wpM2r (ltW jp) j224; rewrite expr2; lra.
rewrite -(real_exponential_add laws).
apply: (le_trans (y := E (-(13%:R*J)))); first by rewrite real_exponential_order.
rewrite real_exponential_negative_inverse real_exponential_natural_multiple.
have ep := real_exponential_positive laws J.
have pe := exprn_gt0 13 ep.
have pj := exprn_gt0 13 jp.
rewrite (lef_pV2 pe pj).
apply: (lerXn2r 13 (ltW jp) (ltW ep)).
by have := real_exponential_tangent laws J; lra.
Qed.

(** Source for [aer_contact_threshold_cost]: blueprint eq:ct:bad-total
    and the estimate after eq:ct:threshold-probability. Both
    the number of tests and the number of scale intervals
    may grow linearly in the large parameter. *)
Theorem aer_contact_threshold_cost (A J : R) (k m : nat) :
    0 <= A -> 224 <= J -> k%:R <= A*E J -> m%:R <= A*E J ->
    (J^+13)^-1 + k%:R*E (-(J^+2/16)) + m%:R*E (-(J^+2/4)) <=
      (1+2*A)*(J^+13)^-1.
Proof.
move=> ap large smallk smallm.
have price := ler_wpM2l ap (error large).
rewrite mulrA in price.
have pos := ltW (real_exponential_positive laws (-(J^+2/16))).
have decay : E (-(J^+2/4)) <= E (-(J^+2/16)).
  by rewrite real_exponential_order; have := sqr_ge0 J; lra.
have kl := le_trans (ler_wpM2r pos smallk) price.
have ml := le_trans (ler_wpM2l (ler0n R m) decay)
  (le_trans (ler_wpM2r pos smallm) price).
by rewrite mulrDl mul1r -mulrA; lra.
Qed.
End Rates.
