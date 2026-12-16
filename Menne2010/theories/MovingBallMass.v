(** Menne (2010), proof of Lemma 3.7, p. 383.
    Weak convergence and convergence of the radius give
    convergence of the mass of closed balls with a null
    limiting sphere. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals ereal topology normedtype sequences lra.
From Federer Require Import MetricClosedBalls CoveringFamilyUP MeasureUP MeasureBasic MeasureSplit
  MeasureContinuityAbove MeasureContinuityBelow ExtendedRealOrderLimit.
From Allard Require Import AllardExtendedLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MovingBallMass.
Variables (R : realType) (X : metricType R).
Variable a : X.
Local Notation B := (metric_open_ball a).
Local Notation C := (metric_closed_ball a).
Variables (mu_ : nat -> set X -> \bar R) (mu : set X -> \bar R).

Theorem menne_3_7_moving_closed_ball_mass (r_ : nat -> R) (r : R) :
  is_measure mu -> (forall j, is_measure (mu_ j)) ->
  0 < r < 1 -> (fun j => (r_ j : R^o)) @ \oo --> r ->
  (forall t, 0 < t < 1 -> measure_measurable mu (B t) /\ measure_measurable mu (C t) /\ (mu (C t) < +oo)%E) ->
  mu (C r `\` B r) = 0%E ->
  (forall t, 0 < t < 1 -> (mu (B t) <= limn_einf (fun j => mu_ j (B t)))%E) ->
  (forall t, 0 < t < 1 -> (limn_esup (fun j => mu_ j (C t)) <= mu (C t))%E) ->
  (fun j => mu_ j (C (r_ j))) @ \oo --> mu (C r).
Proof.
move=> is_mu measure_j /andP [r0 r1] radius measurable sphere lower upper.
pose h := Num.min r (1-r)/2.
have h0 : 0 < h by rewrite /h divr_gt0 ?ltr0n // lt_min r0 subr_gt0.
have hr : h < r.
  have hrmin : Num.min r (1-r) <= r by rewrite ge_min lexx.
  rewrite /h; lra.
have h1 : h < 1-r.
  have hrmin : Num.min r (1-r) <= 1-r by rewrite ge_min lexx orbT.
  rewrite /h; lra.
pose delta j := h/j.+1%:R.
have delta0 j : 0 < delta j by rewrite /delta divr_gt0 ?ltr0n.
have deltah j : delta j <= h.
  have den1 : (1:R) <= j.+1%:R by rewrite ler1n.
  have bound := ler_wpM2l (ltW h0) den1.
  by rewrite mulr1 in bound; rewrite /delta ler_pdivrMr ?ltr0n // mulrC.
have delta_small e : 0 < e -> exists j, delta j < e.
  move=> e0.
  have q0 : 0 <= h/e := divr_ge0 (ltW h0) (ltW e0).
  exists (Num.bound (h/e)); rewrite /delta ltr_pdivrMr ?ltr0n //.
  have bound := archi_boundP q0.
  rewrite (ltr_pdivrMr _ _ e0) in bound.
  apply: lt_le_trans bound _.
  rewrite mulrC (ler_pM2l e0).
  by rewrite ler_nat leqnSn.
pose lower_r j := r-delta j.
pose upper_r j := r+delta j.
have range_lower (index : nat) : 0 < lower_r index < 1.
  apply/andP; split.
  - rewrite /lower_r subr_gt0; exact: le_lt_trans (deltah index) hr.
  - rewrite /lower_r; have := delta0 index; lra.
have range_upper (index : nat) : 0 < upper_r index < 1.
  apply/andP; split.
  - rewrite /upper_r; have := delta0 index; lra.
  - rewrite /upper_r; have := deltah index; lra.
have join_B : \bigcup_j B (lower_r j) = B r.
  apply/seteqP; split=> x.
  - move=> [index _ close]; have inside : lower_r index < r by rewrite /lower_r; have := delta0 index; lra.
    exact: lt_trans close inside.
  - move=> close; have gap : 0 < r-mdist a x by rewrite subr_gt0.
    have [index small] := delta_small _ gap.
    exists index=> //.
    change (is_true (mdist a x < r-delta index)); lra.
have meet_C : \bigcap_j C (upper_r j) = C r.
  apply/seteqP; split=> x.
  - move=> inside; change (is_true (mdist a x <= r)).
    case: (leP (mdist a x) r)=> // far.
    have gap : 0 < mdist a x-r by rewrite subr_gt0.
    have [index small] := delta_small _ gap.
    have at_index : mdist a x <= r+delta index := inside index I.
    lra.
  - move=> close index _; change (is_true (mdist a x <= r+delta index)).
    by apply: le_trans close _; rewrite lerDl (ltW (delta0 index)).
have lower_nested j0 j1 : (j0 <= j1)%N -> B (lower_r j0) `<=` B (lower_r j1).
  move=> order point lower_close.
  have compare : lower_r j0 <= lower_r j1.
    have decreasing : delta j1 <= delta j0.
      have denominator : (j0.+1%:R:R) <= j1.+1%:R by rewrite ler_nat.
      have inverse : (j1.+1%:R:R)^-1 <= (j0.+1%:R:R)^-1.
        have first0 : 0 < (j0.+1%:R:R) by rewrite ltr0n.
        have second0 : 0 < (j1.+1%:R:R) by rewrite ltr0n.
        by rewrite (@lef_pV2 R _ _ second0 first0).
      exact (@ler_wpM2l R h (ltW h0) _ _ inverse).
    by rewrite /lower_r; lra.
  exact: lt_le_trans lower_close compare.
have upper_nested j0 j1 : (j0 <= j1)%N -> C (upper_r j1) `<=` C (upper_r j0).
  move=> order point upper_close.
  have compare : upper_r j1 <= upper_r j0.
    have decreasing : delta j1 <= delta j0.
      have denominator : (j0.+1%:R:R) <= j1.+1%:R by rewrite ler_nat.
      have inverse : (j1.+1%:R:R)^-1 <= (j0.+1%:R:R)^-1.
        have first0 : 0 < (j0.+1%:R:R) by rewrite ltr0n.
        have second0 : 0 < (j1.+1%:R:R) by rewrite ltr0n.
        by rewrite (@lef_pV2 R _ _ second0 first0).
      exact (@ler_wpM2l R h (ltW h0) _ _ inverse).
    by rewrite /upper_r; lra.
  exact: le_trans upper_close compare.
have open_limit := (@measure_continuity_below R X mu is_mu (fun j => B (lower_r j))
  (fun j => (measurable _ (range_lower j)).1) lower_nested).2.
have closed_limit := (@measure_continuity_above R X mu is_mu (fun j => C (upper_r j))
  (fun j => (measurable _ (range_upper j)).2.1) upper_nested (measurable _ (range_upper 0%N)).2.2).2.
have equal : mu (C r) = mu (B r).
  have sub : C r `&` B r = B r by apply: setIidr=> x; exact: ltW.
  by rewrite ((measurable _ (andb_true_intro (conj r0 r1))).1 (C r)) sub sphere adde0.
have finite : mu (C r) \is a fin_num.
  rewrite ge0_fin_numE; last exact: measure_nonnegative is_mu _.
  exact: (measurable _ (andb_true_intro (conj r0 r1))).2.2.
have value : mu (C r) = (fine (mu (C r)))%:E by rewrite fineK.
rewrite join_B -equal in open_limit; rewrite meet_C in closed_limit.
rewrite value; apply: ereal_cvg_eventual_bounds=> c comparison.
- have strict : (c%:E < mu (C r))%E by rewrite value lte_fin.
  have [j large] := open_limit.1 _ strict.
  have mass_large := limn_einf_gt (lt_le_trans (large j (leqnn j)) (lower _ (range_lower j))).
  have radius_large : \forall m \near \oo, lower_r j < r_ m.
    apply: (@real_cvg_eventually_gt R r_ r (lower_r j) radius).
    rewrite /lower_r; have := delta0 j; lra.
  apply: (filterS2 _ _ radius_large mass_large)=> m larger above.
  apply: lt_le_trans above (measure_mono (measure_j m) _).
  by move=> x close; exact: ltW (lt_trans close larger).
- have strict : (mu (C r) < c%:E)%E by rewrite value lte_fin.
  have [j small] := closed_limit.2 _ strict.
  have mass_small := limn_esup_lt (le_lt_trans (upper _ (range_upper j)) (small j (leqnn j))).
  have radius_small : \forall m \near \oo, r_ m < upper_r j.
    apply: (@real_cvg_eventually_lt R r_ r (upper_r j) radius).
    rewrite /upper_r; have := delta0 j; lra.
  apply: (filterS2 _ _ radius_small mass_small)=> m smaller below.
  apply: le_lt_trans (measure_mono (measure_j m) _) below.
  by move=> x close; exact: ltW (le_lt_trans close smaller).
Qed.

End MovingBallMass.
