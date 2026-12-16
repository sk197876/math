(** MK2, Definition 3.3, the first positive cosine zero. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal lra.
From Federer Require Import ExtendedRealBounds RealTrigonometryUP
  CircularTrigonometryUP CircularTrigonometrySealed CircularSineOrder.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PositiveCosineZero.
Variable R : realType.
Local Notation cos := (@CircularTrigonometry.cosine R).
Local Notation p := (@CircularTrigonometry.half_period R).
Local Notation hTrigonometry := (@CircularTrigonometry.laws R).

(** Source for [mk2_positive_cosine_zeroes]: MK2 3.3, the positive
    zero set in the infimum. Use its finite values in the extended
    real order to express set infimum. *)
Definition mk2_positive_cosine_zeroes : set (\bar R) :=
  [set x | exists t : R, 0 < t /\ cos t = 0 /\ x = t%:E].

(** Source for [mk2_pi]: MK2 3.3, the number defined as twice the
    least positive cosine zero. *)
Definition mk2_pi : R := 2 * fine (extended_real_inf mk2_positive_cosine_zeroes).

(** Source for [mk2_positive_cosine_zero_infimum]: MK2 3.3,
    identification of the printed infimum with the quarter-turn.
    Cosine is strictly decreasing on the upper semicircle. *)
Lemma mk2_positive_cosine_zero_infimum :
  extended_real_inf mk2_positive_cosine_zeroes = (p/2)%:E.
Proof.
have hp := real_trigonometry_pi_positive (circular_trig_basic hTrigonometry).
have hhalf : 0 < p/2 by rewrite divr_gt0 // ltr0n.
have hle : p/2 <= p by lra.
have hcos := @circular_cosine_quarter_turn R.
apply/eqP; rewrite eq_le; apply/andP; split.
- apply: extended_real_inf_lower.
  exists (p/2); by split=> //; split.
apply: extended_real_inf_greatest=> x [t [ht [hct ->]]].
rewrite lee_fin.
case: (ltP t (p/2))=> [htlt|_]; last by [].
exfalso.
have htp : t <= p := le_trans (ltW htlt) hle.
have he := @circular_trig_cosine_decreases R _ _ _ _ p hTrigonometry
  t (p/2) (ltW ht) htp (ltW hhalf) hle htlt.
by rewrite hct hcos ltxx in he.
Qed.

(** Source for [mk2_piE]: MK2 3.3, the number defined by the
    first zero agrees with the existing trigonometric half-period. *)
Theorem mk2_piE : mk2_pi = p.
Proof.
rewrite /mk2_pi mk2_positive_cosine_zero_infimum.
change (2 * (p/2) = p).
lra.
Qed.
End PositiveCosineZero.
