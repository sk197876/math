(** Menne (2012), proof of Lemma 6.1. In passing from smooth
    functions to weak gradients, the weak distribution bound
    is preserved by L1 approximation of the centred values. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import MeasureUP MeasureBasic MeasureSplit MeasureIntegralUP MeasureIntegralBounds
  MeasureIntegralUniqueness ZeroUpperIntegral MeasureContinuityBelow ExtendedRealOrderLimit
  ExtendedRealReciprocalBounds MeasureIntegralGraphEquivalence PartialFunctionUP PartialFunctionBasic
  SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationWeakLimit.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (u : X -> R).
Local Notation above f b := [set x : X | (b < `|f x|)%R].
Local Notation recip n := ((n.+1%:R : R)^-1).

Theorem menne_6_1_weak_distribution_limit (t C : R) :
  is_measure mu -> (forall b, measure_measurable mu (above u b)) ->
  (forall e, 0 < e -> exists (v : X -> R) (d : R),
    measure_measurable mu (above v t) /\
    is_measure_integral mu (real_total_integrand (fun x => `|u x-v x|)) d%:E /\
    d <= e /\ (mu (above v t) <= (C+e)%:E)%E) ->
  (mu (above u t) <= C%:E)%E.
Proof.
move=> measure_mu measurable approximations.
have displaced (delta : R) : 0 < delta -> (mu (above u ((t+delta)%R)) <= C%:E)%E.
  move=> delta0; apply: extended_real_reciprocal_upper_bound=> n.
  pose e := recip n/(1+delta^-1).
  have inv_delta0 : 0 < delta^-1 by rewrite invr_gt0.
  have den0 : 0 < 1+delta^-1 := addr_gt0 ltr01 inv_delta0.
  have e0 : 0 < e by rewrite /e divr_gt0 ?invr_gt0 ?ltr0n.
  have [v [d [measured_v [integral [d_cap v_cap]]]]] := approximations e e0.
  pose S := [set x : X | delta < `|u x-v x|].
  have covered : above u (t+delta) `<=` above v t `|` S.
    move=> x ux; case: (ltP t `|v x|)=> vx; first by left.
    right; change (is_true (delta < `|u x-v x|)).
    rewrite -(ltrD2l t).
    apply: lt_le_trans ux _.
    have tri := ler_normD (u x-v x) (v x).
    rewrite subrK in tri.
    apply: le_trans tri _.
    by rewrite [t+_]addrC lerD2l.
  have markov := @nonnegative_upper_integral_superlevel_bound R X mu measure_mu
    (fun x => (`|u x-v x|)%:E) delta ltac:(by move=> x; rewrite lee_fin normr_ge0) delta0.
  have error : (mu S <= (e/delta)%:E)%E.
    have equ : [set x : X | (delta%:E < (`|u x-v x|)%:E)%E] = S.
      by apply/seteqP; split=> x; rewrite /S /mkset lte_fin.
    have integral_total : is_measure_integral mu (partial_function_total (fun x => (`|u x-v x|)%:E)) d%:E.
      by apply: (measure_integral_graph_equivalent _ integral)=> x z; rewrite real_total_integrand_graph.
    have upper_value := measure_upper_integral_unique (measure_upper_integral_specification _ _) integral_total.2.1.
    rewrite equ upper_value in markov.
    have h := le_trans markov (lee_tofin d_cap).
    have positive : (0 < delta%:E)%E by rewrite lte_fin.
    have finite : delta%:E \is a fin_num by [].
    rewrite -(lee_pmul2l finite positive).
    by rewrite -EFinM mulrC divfK ?gt_eqF.
  have split_mass : (mu (above v t `|` S) <= mu (above v t)+mu S)%E.
    rewrite [leLHS](measured_v (above v t `|` S)); apply: leeD.
    - by apply: (measure_mono measure_mu)=> x [_ hx].
    apply: (measure_mono measure_mu)=> x [[hv|hs] not_v].
    - exfalso; exact: not_v hv.
    exact hs.
  have value := le_trans (measure_mono measure_mu covered) (le_trans split_mass (leeD v_cap error)).
  have simplify : C+e+e/delta = C+recip n.
    have he : e*(1+delta^-1) = recip n by rewrite /e divfK ?gt_eqF.
    rewrite -addrA; congr (C+_).
    by rewrite mulrDr mulr1 in he.
  by rewrite -EFinD simplify in value.
pose A n := above u (t+recip n).
have increase n m : (n <= m)%N -> A n `<=` A m.
  move=> nm x nx; apply: le_lt_trans _ nx.
  have le_recip : recip m <= recip n by rewrite lef_pV2 ?posrE ?ltr0n // ler_nat.
  exact: lerD (lexx t) le_recip.
have union_value : (\bigcup_n A n) = above u t.
  apply/seteqP; split=> x.
  - move=> [n _ nx]; apply: le_lt_trans _ nx.
    by rewrite lerDl invr_ge0 ler0n.
  move=> tx; have diff0 : 0 < `|u x| - t by rewrite subr_gt0.
  have [n hn] := positive_reciprocal_nat_small diff0.
  exists n=> //; by rewrite ltrBrDl in hn.
have [_ below] := @measure_continuity_below R X mu measure_mu A (fun n => measurable _) increase.
rewrite union_value in below.
rewrite leNgt; apply/negP=> above_C.
have [n hn] := below.1 _ above_C.
have cap := displaced (recip n) ltac:(by rewrite invr_gt0 ltr0n).
by move: (lt_le_trans (hn n (leqnn n)) cap); rewrite ltxx.
Qed.

End InterpolationWeakLimit.
