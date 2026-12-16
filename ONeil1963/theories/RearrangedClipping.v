(** O'Neil (1963), Lemma 1.4, p. 131. The distribution of the
    clipped part agrees with the original below the clipping level,
    and the excess has a translated distribution. At a rearrangement
    level the Fubini formula changes from the constant cap to the
    original distribution. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import MeasureUP MeasureBasic.
From ONeil1963 Require Import DistributionRearrangement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RearrangedClipping.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (f : X -> R).
Local Notation distribution := (@oneil_1_2_distribution R X mu f).

Theorem oneil_1_4_clipped_distribution (u b : R) :
  is_measure mu -> 0 <= u -> 0 <= b ->
  oneil_1_2_distribution mu (fun x => Num.min u `|f x|) b =
    if b < u then distribution b else 0%E.
Proof.
move=> measure_mu u0 b0.
have sign x : 0 <= Num.min u `|f x| by rewrite le_min u0 normr_ge0.
case: (ltP b u)=> bu.
- congr (mu _); apply/seteqP; split=> x;
    by rewrite /mkset (ger0_norm (sign x)) lt_min bu.
have empty : [set x | b < `|(Num.min u `|f x|)|] = set0.
  apply/seteqP; split=> x; rewrite /mkset (ger0_norm (sign x)) lt_min ltNge bu /=.
  by [].
  by [].
by rewrite /oneil_1_2_distribution empty (measure_empty measure_mu).
Qed.

Theorem oneil_1_4_excess_distribution (u b : R) :
  0 <= b ->
  oneil_1_2_distribution mu (fun x => Num.max 0 (`|f x| - u)) b = distribution (u+b).
Proof.
move=> b0; congr (mu _).
have sign x : 0 <= Num.max 0 (`|f x| - u) by rewrite le_max lexx.
apply/seteqP; split=> x;
  by rewrite /mkset (ger0_norm (sign x)) lt_max ltNge b0 /= ltrBrDl addrC.
Qed.

Theorem oneil_1_4_cap_at_rearrangement_value (t u b : R) :
  is_measure mu -> 0 <= b -> oneil_1_2_rearrangement mu f t = u%:E ->
  (b < u -> Order.min t%:E (distribution b) = t%:E) /\
  (u < b -> Order.min t%:E (distribution b) = distribution b).
Proof.
move=> measure_mu b0 quantile; split.
- move=> bu; have strict : (b%:E < oneil_1_2_rearrangement mu f t)%E by rewrite quantile lte_fin.
  have [c [bc cover]] := (@oneil_1_2_rearrangement_strict_level R X mu f t b b0).1 strict.
  have monotone := @oneil_1_2_distribution_antitone R X mu f measure_mu b c (ltW bc).
  have lower : (t%:E <= distribution b)%E := le_trans cover monotone.
  by rewrite (min_l lower).
move=> ub; apply: min_idPr; rewrite leNgt; apply/negP=> smaller.
have bounds := @oneil_1_2_rearrangement_inverse_bounds R X mu f t b measure_mu b0.
have opposite := bounds.1 (ltW smaller).
by move: opposite; rewrite quantile lee_fin leNgt ub.
Qed.

End RearrangedClipping.
