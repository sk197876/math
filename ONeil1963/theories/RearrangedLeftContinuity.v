(** O'Neil (1963), Definition 1.2, p. 130. The inverse chosen
    at an endpoint equals its limit from below. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring lra.
From Federer Require Import MeasureUP MeasureBasic ExtendedRealBounds.
From ONeil1963 Require Import DistributionRearrangement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RearrangedLeftContinuity.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (f : X -> R).
Local Notation star := (@oneil_1_2_rearrangement R X mu f).
Local Notation distribution := (@oneil_1_2_distribution R X mu f).

Theorem oneil_1_2_rearrangement_left_infimum (s : R) :
  is_measure mu -> 0 < s ->
  star s = extended_real_inf [set star u | u in [set u : R | 0 < u < s]].
Proof.
move=> measure_mu s0.
pose values := [set star u | u in [set u : R | 0 < u < s]].
have lower : (star s <= extended_real_inf values)%E.
  apply: extended_real_inf_greatest=> z [u /andP[_ us] <-].
  exact: (@oneil_1_2_rearrangement_antitone R X mu f u s (ltW us)).
change (star s = extended_real_inf values).
apply/eqP; rewrite eq_le lower /= leNgt; apply/negP=> above.
have star0 := @oneil_1_2_rearrangement_nonnegative R X mu f s.
have [a [a0 [sa av]]] : exists a : R,
    0 <= a /\ (star s < a%:E)%E /\ (a%:E < extended_real_inf values)%E.
  case star_s: (star s)=> [b| |]; last by move: star0; rewrite star_s.
  - rewrite star_s lee_fin in star0.
    move: above; rewrite star_s.
    case infimum: (extended_real_inf values)=> [v| |].
    + rewrite lte_fin=> bv.
      exists ((b+v)/2); rewrite !lte_fin; by repeat split; lra.
    + move=> _; exists (b+1); rewrite lte_fin ltry; by repeat split; lra.
    by [].
  by move: above; rewrite star_s ltNge leey.
have mass_s : (distribution a < s%:E)%E.
  rewrite ltNge; apply/negP=> large.
  have compare := (@oneil_1_2_rearrangement_inverse_bounds R X mu f s a measure_mu a0).1 large.
  by move: sa; rewrite ltNge compare.
have sign : (0 <= distribution a)%E := measure_nonnegative measure_mu _.
have finite : distribution a \is a fin_num.
  by rewrite (ge0_fin_numE sign); exact: lt_trans mass_s (ltry _).
pose c := fine (distribution a).
have c0 : 0 <= c := fine_ge0 sign.
have cs : c < s by move: mass_s; rewrite -(fineK finite) lte_fin.
pose u := (c+s)/2.
have cu : c < u by rewrite /u; lra.
have us : 0 < u < s by rewrite /u; apply/andP; split; lra.
have mass_u : (distribution a < u%:E)%E by rewrite -(fineK finite) lte_fin.
have upper := (@oneil_1_2_rearrangement_inverse_bounds R X mu f u a measure_mu a0).2 mass_u.
have belongs : values (star u) by exists u.
have lower_u := extended_real_inf_lower belongs.
by move: (lt_le_trans av (le_trans lower_u upper)); rewrite ltxx.
Qed.

End RearrangedLeftContinuity.
