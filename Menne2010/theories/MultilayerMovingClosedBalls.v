(** Menne (2010), proof of Lemma 3.12(1), p. 387. Pass a
    lower bound for the mass of closed-ball unions to their
    limit while the finite centres and the common radius
    move. Use compact enlarged unions and continuity from above. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets functions cardinality
  reals ereal topology sequences lra.
From Federer Require Import MetricClosedBalls FiniteRealMaximum MeasureUP MeasureBasic MeasureContinuityAbove
  RadonMeasureUP RadonBorelRegularity ClosedBallMeasureContinuity CompactFiniteCover ExtendedRealOrderTopology.
From Allard Require Import AllardExtendedLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerMovingClosedBalls.
Variables (R : realType) (X : metricType R).
Variable F : {fset X}.
Local Notation K x r := (@metric_closed_ball R X x r).
Local Notation U D r := (\bigcup_(x in D) K x r).
Variables (mu : set X -> \bar R) (mu_ : nat -> set X -> \bar R).
Hypothesis compact_ball : forall x r, 0 <= r -> compact (K x r).
Hypothesis measure_mu : is_measure mu.
Hypothesis radon_mu : is_radon_measure mu.

Lemma menne_3_12_closed_union_right_approximation r (u : \bar R) :
  F != fset0 -> 0 <= r -> (mu (U [set` F] r) < u)%E ->
  exists d : R, 0 < d /\ (mu (U [set` F] (r+d)) < u)%E.
Proof.
move=> nonempty r0 small.
pose d j : R := (j.+1%:R)^-1.
pose A j := U [set` F] (r+d j).
have d0 j : 0 < d j by rewrite /d invr_gt0 ltr0n.
have compact_A j : compact (A j).
  rewrite /A bigcup_fset; apply: bigsetU_compact=> x _.
  apply: compact_ball.
  exact: addr_ge0 r0 (ltW (d0 j)).
have measured_A j : measure_measurable mu (A j) := radon_compact_measurable measure_mu radon_mu (compact_A j).
have monotone i j : (i <= j)%N -> A j `<=` A i.
  move=> ij y [x Fx near]; exists x=> //.
  apply: le_trans near _; rewrite lerD2l /d.
  have i0 : 0 < (i.+1%:R:R) by rewrite ltr0n.
  have j0 : 0 < (j.+1%:R:R) by rewrite ltr0n.
  by rewrite (@lef_pV2 R _ _ j0 i0) ler_nat.
have limit : (\bigcap_j A j) = U [set` F] r.
  apply/seteqP; split=> z.
  - move=> joined.
    have /fset0Pn [a Fa] := nonempty.
    have [x [Fx smallest]] := @finite_nonempty_real_maximum R X [set` F] (fun y => -mdist y z)
      (finite_fset F) (ex_intro _ a Fa).
    exists x=> //.
    rewrite -closed_ball_reciprocal_intersection=> j _.
    have [y Fy near] := joined j Logic.I.
    have shorter := smallest y Fy; rewrite lerN2 in shorter.
    exact: le_trans shorter near.
  - by move=> [x Fx near] j _; exists x=> //; apply: le_trans near _; rewrite lerDl (ltW (d0 j)).
have converges := (@measure_continuity_above R X mu measure_mu A measured_A monotone
  (radon_compact_finite radon_mu (compact_A 0%N))).2.
rewrite limit in converges.
have [j near] := converges.2 u small.
by exists (d j); split; [exact: d0 | exact: near j (leqnn j)].
Qed.

Theorem menne_3_12_moving_closed_union_lower (F_ : nat -> set X) (r_ b_ : nat -> R) (r b : R) :
  F != fset0 -> 0 <= r ->
  (forall j, is_measure (mu_ j)) ->
  (forall K', compact K' -> (limn_esup (fun j => mu_ j K') <= mu K')%E) ->
  (fun j => (r_ j : R^o)) @ \oo --> (r:R^o) ->
  (fun j => (b_ j : R^o)) @ \oo --> (b:R^o) ->
  (forall e, 0 < e -> \forall j \near \oo,
    forall x, F_ j x -> exists y, y \in F /\ mdist x y <= e) ->
  (\forall j \near \oo, ((b_ j)%:E <= mu_ j (U (F_ j) (r_ j)))%E) ->
  (b%:E <= mu (U [set` F] r))%E.
Proof.
move=> nonempty r0 measure_j upper_compact radius bound_limit approach lower.
rewrite leNgt; apply/negP=> smaller.
have [q [low high]] := @extended_rationals_order_dense R _ _ smaller.
have [d [d0 enlarged]] := menne_3_12_closed_union_right_approximation nonempty r0 low.
pose A := U [set` F] (r+d).
have compact_A : compact A.
  rewrite /A bigcup_fset; apply: bigsetU_compact=> x _; apply: compact_ball.
  exact: addr_ge0 r0 (ltW d0).
have eventually_small := limn_esup_lt (le_lt_trans (upper_compact _ compact_A) enlarged).
have high_R : (ratr q : R) < b by move: high; rewrite lte_fin.
have eventually_large := real_cvg_eventually_gt bound_limit high_R.
have half0 : 0 < d/2 by rewrite divr_gt0 ?ltr0n.
have upper_r : r < r+d/2 by rewrite ltrDl.
have eventually_r := real_cvg_eventually_lt radius upper_r.
have contains : \forall j \near \oo, U (F_ j) (r_ j) `<=` A.
  apply: (filterS2 _ _ eventually_r (approach _ half0))=> j r_size match_centres z [x Fx near].
  have [y [Fy close]] := match_centres x Fx.
  exists y=> //.
  change (is_true (mdist x z <= r_ j)) in near.
  change (is_true (mdist y z <= r+d)).
  have tri := metric_triangle y x z; rewrite (metric_sym y x) in tri.
  lra.
have F_nat := @filter_filter nat \oo eventually_filter.
have [j [[included large] [small q_j]]] := filter_ex (@filterI nat \oo F_nat _ _
  (@filterI nat \oo F_nat _ _ contains lower)
  (@filterI nat \oo F_nat _ _ eventually_small eventually_large)).
have high_j : ((ratr q : R)%:E < (b_ j)%:E)%E by rewrite lte_fin.
have contradiction := lt_le_trans high_j (le_trans large (measure_mono (measure_j j) included)).
by move: (lt_trans contradiction small); rewrite ltxx.
Qed.

End MultilayerMovingClosedBalls.
