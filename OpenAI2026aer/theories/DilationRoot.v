(** OpenAI (2026), Corollary 2.8. The constants for the
    moment and support bounds after matching. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealPower RealPowerDivision RealPowerNaturalHausdorff
  RealPowerSuccessor RealPowerContinuity RealPowerHalfNatural RealPowerExponentOrder
  RealExponentialUP RealExponentialSealed RealExponentialLaws GeometricPowerBounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DilationRoot.
Variable R : realType.
Local Notation pow := (@real_power R).

(** Source for [aer_moment_power]: blueprint eq:lt:config-moment.
    Undo the pth root in the estimate of the normalised moment. *)
Lemma aer_moment_power (x y p : R) :
  0 <= x -> 0 < p -> pow x p^-1 <= y -> x <= pow y p.
Proof.
move=> xn pp bound.
have ip : 0 < p^-1 by rewrite invr_gt0.
have hi := real_power_monotone (real_power_nonnegative x p^-1) bound pp.
have eq := real_power_root_cancel xn ip.
by rewrite invrK in eq; rewrite eq in hi.
Qed.

(** Source for [aer_dilation_moment_constant]: blueprint
    eq:lt:polynomial-dilation. The coefficient B comes from
    the local moment, C from the comparison width and M
    from the uniform mass estimate. *)
Definition aer_dilation_moment_constant (B C M p : R) :=
  pow (pow 2 p * (pow `|B| p + pow (4*C) p*M)) p^-1.

(** Source for [aer_dilation_root]: blueprint eq:lt:polynomial-dilation
    and eq:lt:config-moment. Here r is the physical radius and v
    the volume normalisation. The argument permits zero energy. *)
Theorem aer_dilation_root (r v d a b B C M p : R) :
  0 < r -> 0 < v -> 0 <= a -> 0 <= b -> 0 < C -> 0 <= M -> 0 < p ->
  pow (v^-1*b) p^-1 <= B*r*Num.sqrt d ->
  a <= pow 2 p * (b + pow (4*(C*r*Num.sqrt d)) p * (M*v)) ->
  pow (v^-1*a) p^-1 <= aer_dilation_moment_constant B C M p * r * Num.sqrt d.
Proof.
move=> rp vp an bn cp mn pp root bound.
pose z := r*Num.sqrt d.
pose K := (pow 2 p * (pow `|B| p + pow (4*C) p*M)).
have zn := mulr_ge0 (ltW rp) (sqrtr_ge0 d).
have ip : 0 < v^-1 by rewrite invr_gt0.
have ep : 0 < p^-1 by rewrite invr_gt0.
have cn := mulr_ge0 (ler0n R 4) (ltW cp).
have one := le_trans root (ler_wpM2r (sqrtr_ge0 d) (ler_wpM2r (ltW rp) (ler_norm B))).
rewrite -mulrA in one.
have lo := aer_moment_power (mulr_ge0 (ltW ip) bn) pp one.
rewrite (real_power_product _ (normr_ge0 _) zn) in lo.
have eq : 4*(C*r*Num.sqrt d) = 4*C*z by rewrite /z !mulrA.
rewrite eq (real_power_product _ cn zn) in bound.
have scaled : b <= pow `|B| p * pow z p * v by move: lo; rewrite [v^-1*b]mulrC ler_pdivrMr.
have kn := mulr_ge0 (real_power_nonnegative 2 p) (addr_ge0 (real_power_nonnegative `|B| p)
  (mulr_ge0 (real_power_nonnegative (4*C) p) mn)).
have hi : v^-1*a <= K * pow z p.
  rewrite mulrC ler_pdivrMr //.
  apply: (le_trans bound).
  apply: (le_trans (ler_wpM2l (real_power_nonnegative 2 p) (lerD scaled (lexx _)))).
  by rewrite /K le_eqVlt; apply/orP; left; apply/eqP; ring.
have end0 := real_power_monotone (mulr_ge0 (ltW ip) an) hi ep.
rewrite (real_power_product _ kn (real_power_nonnegative z p)) (real_power_root_cancel zn pp) in end0.
by rewrite -mulrA; exact end0.
Qed.

(** Source for [aer_dilation_sup_shift]: blueprint eq:lt:config-sup
    and eq:lt:polynomial-dilation. Absorb the matching width
    in the weaker power of the energy. *)
Lemma aer_dilation_sup_shift (a b C B r d beta : R) :
  0 < r -> 0 < C -> 0 <= d <= 1 -> 0 < beta -> beta < 1/2 ->
  a <= b + 4*(C*r*Num.sqrt d) ->
  b <= B*r*pow d beta ->
  a <= (B+4*C)*r*pow d beta.
Proof.
move=> rp cp /andP[dn low] bp bh near hi.
have ge := real_power_exponent_order_below_one dn low bp (ltW bh).
have eq : pow d (1/2) = Num.sqrt d.
  case: (eqVneq d 0)=> [->|ne].
  - by rewrite real_power_zero_base ?sqrtr0 // gt_eqF ?divr_gt0.
  by rewrite real_power_positive_square_root // lt_neqAle eq_sym ne dn.
rewrite eq in ge.
apply: (le_trans near).
rewrite (mulrDl B (4*C)) (mulrDl (B*r)).
apply: (lerD hi).
rewrite !mulrA.
exact (ler_wpM2l (mulr_ge0 (mulr_ge0 (ler0n R 4) (ltW cp)) (ltW rp)) ge).
Qed.
End DilationRoot.
