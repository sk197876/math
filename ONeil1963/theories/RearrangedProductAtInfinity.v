(** O'Neil (1963), Corollary 1.6, pp. 133–134.
    Integrability of the product of the decreasing averages makes
    the upper endpoint term vanish in integration by parts. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal set_interval ring lra.
From Federer Require Import MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  SummableRealFunctionUP SummableIncreasingCutoffTails TotalScalarCutoff RealTotalCharacteristicBounds
  LebesgueScalarMeasure EuclideanLebesgueBoxes.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage RearrangedAverageMonotone RearrangedPrimitive.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RearrangedProductAtInfinity.
Variable R : realType.
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Variable F : R -> R.
Local Notation size n := (n.+1%:R:R).
Local Notation A n := (`[-size n,size n]%classic : set R).

Lemma oneil_1_6_monotone_integrable_boundary (c : R) :
  (forall t, 0 <= F t) -> (forall t u, c < t -> t <= u -> F u <= F t) ->
  is_measure_summable L (real_total_integrand F) ->
  forall eps, 0 < eps -> exists a, 0 < a /\ forall t, a <= t -> t*F t <= eps.
Proof.
move=> F0 decreasing [mass total] eps eps0.
have measurable_A n : measure_measurable L (A n) := lebesgue_scalar_segment_measurable _ _.
have increasing a b : (a <= b)%N -> A a `<=` A b.
  move=> ab t; rewrite !set_itvcc=> /andP[lower upper].
  have size_le : size a <= size b by rewrite ler_nat.
  apply/andP; split; last exact: le_trans upper size_le.
  by apply: le_trans _ lower; rewrite lerN2.
have cover : measure_almost_everywhere L [set t | F t=0 \/ exists n, A n t].
  apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> t _; right.
  exists (Num.bound `|t|).
  have h : `|t| <= size (Num.bound `|t|).
    by apply: le_trans (ltW (archi_boundP (normr_ge0 t))) _; rewrite ler_nat leqnSn.
  by rewrite set_itvcc; move: h; rewrite ler_norml.
have [tail [integral small]] := @summable_increasing_cutoff_tails R R L LM F mass (fun n => A n)
  F0 total measurable_A increasing cover.
have [N small_N] := small (eps/2) (divr_gt0 eps0 (ltr0n R 2)).
pose a := Num.max 0 c+size N.
have a_N : size N <= a by rewrite /a lerDr le_max lexx.
have a0 : 0 < a by apply: lt_le_trans _ a_N; rewrite ltr0n.
have c_a : c < a.
  apply: le_lt_trans (ltac:(by rewrite le_max lexx ?orbT) : c <= Num.max 0 c) _.
  by rewrite /a ltrDl ltr0n.
exists (2*a+2); split; first by lra.
move=> t large.
have first : a < t/2 by lra.
have past_c := lt_trans c_a first.
have half_le : t/2 <= t by lra.
pose interval := (`[t/2,t]%classic : set R).
case: (ltP 0 (F t))=> Ft.
- have from_interval : ((F t)%:E*L interval <= (tail N)%:E)%E.
    apply: (@real_total_integral_level_lower_bound R R L LM interval
      (total_scalar_cutoff (~` A N) F) _ (F t) (lebesgue_scalar_segment_measurable _ _) Ft (integral N)).
    + move=> u; case: (pselect ((~` A N) u))=> off.
      * by rewrite (total_scalar_cutoff_on F off); exact: F0.
      by rewrite (total_scalar_cutoff_off F off).
    move=> u; rewrite /interval set_itvcc=> /andP[lo hi].
    have off : (~` A N) u.
      rewrite set_itvcc=> /andP[_ inside].
      move: (lt_le_trans (le_lt_trans a_N first) lo); by rewrite ltNge inside.
    rewrite (total_scalar_cutoff_on F off).
    exact: decreasing u t (lt_le_trans past_c lo) hi.
  rewrite /interval lebesgue_scalar_segment // -EFinM lee_fin in from_interval.
  have half : t-t/2=t/2 by lra.
  have equal : F t*(t-t/2)=t*F t/2 by rewrite half mulrA [F t*t]mulrC.
  rewrite equal in from_interval.
  have bound := le_lt_trans from_interval (small_N N (leqnn N)).
  by apply: ltW; move: bound; rewrite ltr_pM2r ?invr_gt0 ?ltr0n.
have zero : F t=0 by apply/eqP; rewrite eq_le Ft F0.
by rewrite zero mulr0 ltW.
Qed.

End RearrangedProductAtInfinity.

Section RearrangedAveragesAtInfinity.
Variables (R : realType) (X Y : choiceType) (mu : set X -> \bar R) (nu : set Y -> \bar R).
Variables (f : X -> R) (g : Y -> R) (s : R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation A := (@oneil_1_2_rearranged_average R X mu f).
Local Notation B := (@oneil_1_2_rearranged_average R Y nu g).
Local Notation S := [set t : R | s < t].
Local Notation F t := (fine (A t)*fine (B t)).

Theorem oneil_1_6_rearranged_averages_boundary :
  is_measure mu -> is_measure nu ->
  (forall v, measure_measurable mu [set x | v < `|f x|]) ->
  (forall v, measure_measurable nu [set y | v < `|g y|]) ->
  0 < s -> (A s < +oo)%E -> (B s < +oo)%E ->
  is_measure_summable L (real_total_integrand (total_scalar_cutoff S (fun t => F t))) ->
  forall eps, 0 < eps -> exists a, s < a /\ forall t, a <= t -> t*F t <= eps.
Proof.
move=> measure_mu measure_nu levels_f levels_g s0 finite_A finite_B summable.
have [f_finite _] := @oneil_1_2_finite_average_and_density R X mu f s measure_mu levels_f s0 finite_A.
have [g_finite _] := @oneil_1_2_finite_average_and_density R Y nu g s measure_nu levels_g s0 finite_B.
have A0 t : 0 < t -> 0 <= fine (A t).
  move=> t0; apply: fine_ge0.
  exact: le_trans (@oneil_1_2_rearrangement_nonnegative R X mu f t)
    (@oneil_1_2_rearrangement_below_average R X mu f t t0).
have B0 t : 0 < t -> 0 <= fine (B t).
  move=> t0; apply: fine_ge0.
  exact: le_trans (@oneil_1_2_rearrangement_nonnegative R Y nu g t)
    (@oneil_1_2_rearrangement_below_average R Y nu g t t0).
pose H := total_scalar_cutoff S (fun t => F t).
have H0 t : 0 <= H t.
  case: (pselect (S t))=> at_t; last by rewrite /H (total_scalar_cutoff_off _ at_t).
  have t0 := lt_trans s0 at_t.
  by rewrite /H (total_scalar_cutoff_on _ at_t) mulr_ge0 ?A0 ?B0.
have decreasing t u : s < t -> t <= u -> H u <= H t.
  move=> st tu; have su := lt_le_trans st tu.
  have t0 := lt_trans s0 st; have u0 := lt_trans s0 su.
  have Af := @oneil_1_2_rearranged_average_antitone R X mu f t u measure_mu levels_f t0 tu.
  have Bg := @oneil_1_2_rearranged_average_antitone R Y nu g t u measure_nu levels_g t0 tu.
  rewrite -(fineK (f_finite t t0)) -(fineK (f_finite u u0)) lee_fin in Af.
  rewrite -(fineK (g_finite t t0)) -(fineK (g_finite u u0)) lee_fin in Bg.
  rewrite /H (total_scalar_cutoff_on _ (su : S u)) (total_scalar_cutoff_on _ (st : S t)).
  exact: ler_pM (A0 u u0) (B0 u u0) Af Bg.
move=> eps eps0.
have [a [a0 bound]] := @oneil_1_6_monotone_integrable_boundary R H s H0 decreasing summable eps eps0.
have grow : a <= a+s by rewrite lerDl ltW.
have greater : s < a+s by rewrite ltrDr.
exists (a+s); split=> // t large.
have h := bound t (le_trans grow large).
by rewrite /H (total_scalar_cutoff_on _ (lt_le_trans greater large : S t)) in h.
Qed.

End RearrangedAveragesAtInfinity.
