(** Menne (2009), 2.5, p. 256. The closed-ball
    small-variation hypothesis gives the same inequality
    on each smaller open ball. Exhaust the open ball by
    increasing concentric closed balls. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology lra.
From Federer Require Import CoveringFamilyUP MetricClosedBalls MeasureUP MeasureBasic
  MeasureContinuityBelow StieltjesContinuityPoints ExtendedPositivePower RealPower.
From Allard Require Import AllardMonotonicityDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OpenBallSmallness.
Variables (R : realType) (X : metricType R).
Variables (mu eta : set X -> \bar R) (a : X) (n : nat) (r epsilon : R).
Local Notation B := (metric_open_ball a).
Local Notation C := (metric_closed_ball a).
Local Notation power := (1-(n.+1%:R : R)^-1).

Lemma menne2009_2_5_radial_open_variation (t : R) :
  is_measure mu -> is_measure eta -> 0 <= epsilon -> 0 < t < r ->
  mu (B t) \is a fin_num ->
  (forall s, 0 < s < r -> measure_measurable eta (C s)) ->
  (forall s, 0 < s < r -> (eta (C s) <= epsilon%:E * extended_positive_power (mu (C s)) power)%E) ->
  (eta (B t) <= epsilon%:E * extended_positive_power (mu (B t)) power)%E.
Proof.
move=> measure_mu measure_eta eps0 /andP [t0 tr] finite_t meas_closed closed_bound.
pose s (j : nat) := t-t/j.+2%:R.
have j0 j : 0 < (j.+2%:R : R) by rewrite ltr0n.
have positive j : 0 < s j.
  rewrite /s subr_gt0 ltr_pdivrMr // -[t in ltLHS]mulr1.
  by rewrite ltr_pM2l // ltr1n.
have small j : s j < t.
  have d0 : 0 < t/j.+2%:R by rewrite divr_gt0.
  by rewrite /s ltrBlDr ltrDl.
have s_range j : 0 < s j < r by rewrite positive (lt_trans (small j) tr).
have C_B j : C (s j) `<=` B t.
  by move=> x hx; exact: le_lt_trans hx (small j).
have nested j k : (j <= k)%N -> C (s j) `<=` C (s k).
  move=> jk x ball_x; apply: le_trans ball_x _.
  have inv_order : ((k.+2%:R : R)^-1 <= (j.+2%:R : R)^-1).
    by rewrite (lef_pV2 (j0 k) (j0 j)) ler_nat !ltnS.
  by rewrite /s lerD2l lerN2; exact: (ler_wpM2l (ltW t0) inv_order).
have covers : \bigcup_j C (s j) = B t.
  apply/seteqP; split=> [x [j _ inside]|x inside]; first exact: C_B j x inside.
  have d0 : 0 < t-mdist a x by rewrite subr_gt0.
  have [j small_j] := @allard_radius_sequence_small R t (t-mdist a x) (ltW t0) d0.
  exists j=> //.
  have h := small_j j (leqnn j).
  change (is_true (mdist a x <= s j)).
  by rewrite /s lerBrDl addrC; move: h; rewrite ltrBrDl=> /ltW.
have limit := @measure_continuity_below R X eta measure_eta (fun j => C (s j))
  (fun j => meas_closed _ (s_range j)) nested.
rewrite covers in limit.
apply: (extended_increases_to_le_bound limit)=> j.
have h := closed_bound _ (s_range j).
have m0 := measure_nonnegative measure_mu (C (s j)).
have m_le := measure_mono measure_mu (C_B j).
have finite_j : mu (C (s j)) \is a fin_num.
  rewrite (ge0_fin_numE m0); apply: le_lt_trans m_le _.
  by rewrite -(fineK finite_t) ltey.
have power_le : (extended_positive_power (mu (C (s j))) power <=
    extended_positive_power (mu (B t)) power)%E.
  case: (posnP n)=> [n0|n0].
  - by rewrite n0 -(fineK finite_j) -(fineK finite_t) /extended_positive_power invr1 subrr !real_power_zero_exponent.
  - apply: extended_positive_power_monotone m0 m_le _.
    by rewrite subr_gt0 invf_lt1 ?ltr0n // ltr1n.
have eps_nonnegative : (0 <= epsilon%:E)%E by rewrite lee_fin.
exact: le_trans h (lee_wpmul2l eps_nonnegative power_le).
Qed.

End OpenBallSmallness.
