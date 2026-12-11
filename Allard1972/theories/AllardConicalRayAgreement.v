(** Allard (1972), end of the proof of 5.2(2)(b), p. 447.
    On a bounded positive range, agreement on the closed
    lower rays of the radius gives agreement on every
    open radial interval, including those reaching an endpoint. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology lra.
From Federer Require Import RealMetricBackground MeasureUP MeasureBasic
  MeasureContinuityBelow FiniteMeasurableDifferenceValue
  ExtendedIncreasingLimitSupremum ExtendedRealBoundsUP
  TopologicalBorel BorelRegularMeasureUP ContinuousBorelPreimages
  CountableOrderIntervals.
From Allard Require Import AllardMonotonicityDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConicalRayAgreement.
Variables (R : realType) (X : topologicalType) (b : R).
Variables (mu nu : set X -> \bar R) (radius : X -> real_line_metric R).
Local Notation C r := [set x : X | radius x <= r].
Local Notation O r := [set x : X | radius x < r].

Theorem allard_radial_measures_agree_on_open_interval :
  0 < b -> continuous radius -> (forall x, 0 < radius x < b) ->
  is_measure mu -> is_measure nu -> is_borel_regular_measure mu ->
  is_borel_regular_measure nu -> (mu setT < +oo)%E -> (nu setT < +oo)%E ->
  (forall r, 0 < r < b -> mu (C r) = nu (C r)) ->
  forall s t, mu [set x : X | s < radius x < t] =
    nu [set x : X | s < radius x < t].
Proof.
move=> b0 continuous_radius range_radius measure_mu measure_nu regular_mu
  regular_nu finite_mu finite_nu compare_closed.
have borel_C r : borel_set (C r).
  change (borel_set (radius @^-1` [set t : real_line_metric R | t <= r])).
  apply: (@continuous_borel_preimage X (real_line_metric R) radius continuous_radius).
  exact: (@closed_borel_set (real_line_metric R) _
    (@order_closed_lower_ray_closed _ [the orderTopologicalType _ of R^o] r)).
have measurable_C_mu r := borel_regular_borel_measurable measure_mu regular_mu (borel_C r).
have measurable_C_nu r := borel_regular_borel_measurable measure_nu regular_nu (borel_C r).
have compare_open r : mu (O r) = nu (O r).
  case: (ltP 0 r)=> [r0|r_nonpositive]; last first.
    have -> : O r = set0.
      apply/seteqP; split=> // x xr; have [x0 _] := andP (range_radius x).
      by exfalso; move: (lt_le_trans (lt_trans x0 xr) r_nonpositive); rewrite ltxx.
    by rewrite (measure_empty measure_mu) (measure_empty measure_nu).
  pose d := Num.min r b.
  have d0 : 0 < d by rewrite /d lt_min r0 b0.
  have d_r : d <= r by rewrite /d ge_min lexx.
  have d_b : d <= b by rewrite /d ge_min lexx orbT.
  pose a i := d-d/i.+2%:R.
  have a_range i : 0 < a i < d.
    have term0 : 0 < d/i.+2%:R by rewrite divr_gt0 ?ltr0n.
    have term_small : d/i.+2%:R < d.
      by rewrite ltr_pdivrMr ?ltr0n // -[d in ltLHS]mulr1 ltr_pM2l ?ltr1n.
    by rewrite /a subr_gt0 term_small ltrBlDr ltrDl term0.
  have a_mono i j : (i <= j)%N -> a i <= a j.
    move=> ij.
    have division : d/j.+2%:R <= d/i.+2%:R.
      by rewrite (ler_pM2l d0) lef_pV2 ?posrE ?ltr0n // ler_nat !ltnS.
    exact: lerB (lexx d) division.
  have union : (\bigcup_i C (a i)) = O r.
    apply/seteqP; split=> x.
    - move=> [i _ xi]; have [_ aid] := andP (a_range i).
      exact: lt_le_trans (le_lt_trans xi aid) d_r.
    - move=> xr; have [_ xb] := andP (range_radius x).
      have xd : radius x < d by rewrite /d lt_min xr xb.
      have [i small] := @allard_radius_sequence_small R d (d-radius x) (ltW d0)
        (ltac:(by rewrite subr_gt0)).
      exists i; first exact I.
      change (is_true (radius x <= d-d/i.+2%:R)).
      rewrite lerBrDr.
      by apply: ltW; move: (small i (leqnn i)); rewrite ltrBrDl.
  have limits_mu := @measure_continuity_below R X mu measure_mu (fun i => C (a i))
    (fun i => measurable_C_mu (a i)) (fun i j ij x hx => le_trans hx (a_mono i j ij)).
  have limits_nu := @measure_continuity_below R X nu measure_nu (fun i => C (a i))
    (fun i => measurable_C_nu (a i)) (fun i j ij x hx => le_trans hx (a_mono i j ij)).
  have sequence : (fun i => mu (C (a i))) = (fun i => nu (C (a i))).
    apply: funext=> i; have [ai0 aid] := andP (a_range i).
    by apply: compare_closed; rewrite ai0 (lt_le_trans aid d_b).
  rewrite union sequence in limits_mu; rewrite union in limits_nu.
  exact: (extended_real_supremum_unique
    (extended_increasing_limit_supremum limits_mu) (extended_increasing_limit_supremum limits_nu)).
have compare_all_closed r : mu (C r) = nu (C r).
  case: (ltP 0 r)=> [r0|r_nonpositive]; last first.
    have -> : C r = set0.
      apply/seteqP; split=> // x xr; have [x0 _] := andP (range_radius x).
      by exfalso; move: (lt_le_trans x0 (le_trans xr r_nonpositive)); rewrite ltxx.
    by rewrite (measure_empty measure_mu) (measure_empty measure_nu).
  case: (ltP r b)=> [rb|br]; first by apply: compare_closed; rewrite r0 rb.
  have -> : C r = O b.
    apply/seteqP; split=> x _.
    - exact: (andP (range_radius x)).2.
    - exact: le_trans (ltW (andP (range_radius x)).2) br.
  exact: compare_open.
move=> s t; case: (ltP s t)=> [st|ts]; last first.
  have -> : [set x : X | s < radius x < t] = set0.
    apply/seteqP; split=> // x /andP [sx xt].
    by exfalso; move: (lt_le_trans (lt_trans sx xt) ts); rewrite ltxx.
  by rewrite (measure_empty measure_mu) (measure_empty measure_nu).
have included : C s `<=` O t by move=> x xs; exact: le_lt_trans xs st.
have difference : [set x : X | s < radius x < t] = O t `\` C s.
  apply/seteqP; split=> x.
  - move=> /andP [sx xt]; split; first exact: xt.
    move=> xs; have le_s : radius x <= s := xs.
    by move: (lt_le_trans sx le_s); rewrite ltxx.
  - move=> [xt xs]; apply/andP; split; last exact: xt.
    by rewrite ltNge; apply/negP; exact: xs.
have finite_open_mu := le_lt_trans (measure_mono measure_mu (subsetT (O t))) finite_mu.
have finite_open_nu := le_lt_trans (measure_mono measure_nu (subsetT (O t))) finite_nu.
by rewrite difference
  (finite_measurable_difference_value measure_mu (measurable_C_mu s) included finite_open_mu)
  (finite_measurable_difference_value measure_nu (measurable_C_nu s) included finite_open_nu)
  compare_all_closed compare_open.
Qed.

End ConicalRayAgreement.
