(** O'Neil (1963), Definition 1.2, p. 130. The strict superlevel
    of the decreasing rearrangement agrees with an initial interval
    up to its finite right endpoint. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import MeasureUP MeasureBasic MeasureContinuityBelow ExtendedRealOrderLimit
  ArchimedeanReciprocal.
From ONeil1963 Require Import DistributionRearrangement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RearrangedSuperlevels.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (f : X -> R).
Local Notation distribution := (@oneil_1_2_distribution R X mu f).
Local Notation rearranged := (@oneil_1_2_rearrangement R X mu f).
Local Notation level a := [set x : X | a < `|f x|].

Theorem oneil_1_2_rearranged_superlevel_bounds :
  is_measure mu -> (forall a, measure_measurable mu (level a)) ->
  forall a s : R, 0 <= a ->
    ((s%:E < distribution a)%E -> (a%:E < rearranged s)%E) /\
    ((a%:E < rearranged s)%E -> (s%:E <= distribution a)%E).
Proof.
move=> measure_mu measurable a s a0.
pose t n := a+(n.+1%:R : R)^-1.
pose F n := level (t n).
have increasing n m (nm : (n <= m)%N) : F n `<=` F m.
  move=> z zn.
  have compare : t m <= t n.
    rewrite /t lerD2l (@lef_pV2 R _ _ (ltr0n R m.+1) (ltr0n R n.+1)).
    by rewrite ler_nat.
  exact: le_lt_trans compare zn.
have covered : \bigcup_n F n = level a.
  apply/seteqP; split=> z.
  - move=> [n _ zn].
    have a_t : a < t n by rewrite /t ltrDl invr_gt0 ltr0n.
    exact: lt_trans a_t zn.
  move=> high.
  have d0 : 0 < `|f z| - a by rewrite subr_gt0.
  have [n near] := real_reciprocal_below d0.
  exists n=> //.
  change (a+(n.+1%:R : R)^-1 < `|f z|).
  by move: near; rewrite ltrBrDl addrC.
have upto := @measure_continuity_below R X mu measure_mu F (fun n => measurable (t n)) increasing.
rewrite covered in upto.
split.
- move=> inside.
  have [N upper] := upto.2.1 _ inside.
  apply: (@oneil_1_2_rearrangement_strict_level R X mu f s a a0).2.
  exists (t N); split.
  + by rewrite /t ltrDl invr_gt0 ltr0n.
  exact: ltW (upper N (leqnn N)).
move=> strict.
have [b [ab below]] := (@oneil_1_2_rearrangement_strict_level R X mu f s a a0).1 strict.
exact: le_trans below (@oneil_1_2_distribution_antitone R X mu f measure_mu a b (ltW ab)).
Qed.

End RearrangedSuperlevels.
