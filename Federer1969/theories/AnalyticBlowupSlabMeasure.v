(** Federer (1969), 4.3.18, p. 459. The variation in the
    open slabs 0 < t < e tends to zero as e decreases to zero.
    The time-zero trace is excluded from all these slabs. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal.
From Federer Require Import MeasureUP MeasureBasic MeasureContinuityAbove
  ExtendedRealOrderLimit FlatChainsModNuIntervalExhaustion.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticBlowupSlabMeasure.
Variable R : realType.
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable u : X -> R.
Variable K : set X.
Local Notation slab e := [set x | K x /\ 0 < u x /\ u x < e].
Hypothesis hSlab : forall e, measure_measurable mu (slab e).
Hypothesis hFinite : (mu (slab (1:R)%R) < +oo)%E.

(** Source for [analytic_blowup_slab_measure_small]: Federer 4.3.18,
    p. 459, by continuity from above, 2.1.3(5), p. 55. The compact
    spatial cut and bounded time interval supply the finite measure. *)
Lemma analytic_blowup_slab_measure_small (delta : R) : 0 < delta ->
  exists a : R, 0 < a /\ forall e, e <= a -> (mu (slab e) < delta%:E)%E.
Proof.
move=> hd.
pose a k := (k.+1%:R:R)^-1.
pose F k := slab (a k).
have hMono n m : (n <= m)%N -> F m `<=` F n.
  move=> hnm x [hx [hp ht]]; repeat split=> //.
  exact: (lt_le_trans ht (@nu_inv_succ_mono R n m hnm)).
have h0 : (mu (F 0%N) < +oo)%E by rewrite /F /a /= invr1.
have hEmpty : (\bigcap_k F k) = set0.
  apply/seteqP; split=> x; last by move=> [].
  move=> hx.
  have [_ [hp _]] := hx 0%N Logic.I.
  have [k hk] := @nu_inv_succ_small R (u x) hp.
  have [_ [_ ht]] := hx k Logic.I.
  by have := lt_trans ht hk; rewrite ltxx.
have hLim := @measure_continuity_above R X mu hm F (fun j => hSlab (a j)) hMono h0.
rewrite hEmpty (measure_empty hm) in hLim.
have hdE : (0 < delta%:E)%E by change (((0:R)%:E < delta%:E)%E); rewrite lte_fin.
have [k hk] := hLim.2.2 _ hdE.
exists (a k); split; first exact: nu_inv_succ_gt0.
move=> e he.
apply: le_lt_trans _ (hk k (leqnn k)).
apply: (@measure_mono R X mu hm _ _)=> x [hx [hp ht]].
by repeat split=> //; exact: (lt_le_trans ht he).
Qed.

(** Source for [analytic_blowup_closed_slab_measure_small]: the
    open-closed slab of 4.3.18, p. 459, lies inside an open slab
    with a larger upper endpoint and the same zero lower endpoint. *)
Lemma analytic_blowup_closed_slab_measure_small (delta : R) : 0 < delta ->
  exists a : R, 0 < a /\ forall e, e <= a ->
    (mu [set x | K x /\ (0 < u x)%R /\ (u x <= e)%R] < delta%:E)%E.
Proof.
move=> hd.
have [a [ha hA]] := analytic_blowup_slab_measure_small hd.
have hTwo : 0 < (2:R) by rewrite ltr0n.
exists (a/2); split; first exact: divr_gt0 ha hTwo.
move=> e he.
apply: le_lt_trans _ (hA a (lexx a)).
apply: (@measure_mono R X mu hm _ _)=> x [hx [hp hu]].
have haa : a/2 < a.
  by rewrite ltr_pdivrMr // -{1}(mulr1 a) ltr_pM2l //; change ((1%:R:R)<2%:R); rewrite ltr_nat.
by split=> //; split=> //; exact: le_lt_trans hu (le_lt_trans he haa).
Qed.
End AnalyticBlowupSlabMeasure.
