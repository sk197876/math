(** Menne (2010), proof of Lemma 3.6, p. 382. Between the
    open unions of two radii lies a compact union of closed
    balls. Pass the lower and upper mass bounds through
    these inclusions using Allard 2.6(2)(c). *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals ereal topology normedtype sequences lra.
From Federer Require Import MetricClosedBalls CoveringFamilyUP MeasureUP MeasureBasic RadonMeasureUP
  CompactFiniteCover FinitePositiveRadiusCutoff RealMetricBackground.
From Allard Require Import AllardExtendedLimits.
From Menne2010 Require Import MultilayerFirstCrossing MultilayerMovingSetInclusion.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerMovingBallMass.
Variables (R : realType) (X : metricType R).
Variables (F : {fset X}) (F_ : nat -> set X).
Variables (mu : set X -> \bar R) (mu_ : nat -> set X -> \bar R).
Local Notation U S t := (\bigcup_(x in S) @metric_open_ball R X x t).
Local Notation C S t := (\bigcup_(x in S) @metric_closed_ball R X x t).

Hypothesis all_balls : forall x r, 0 <= r -> compact (@metric_closed_ball R X x r).
Hypothesis measure_mu : is_measure mu.
Hypothesis radon_mu : is_radon_measure mu.
Hypothesis measure_mu_ : forall j, is_measure (mu_ j).
Hypothesis lower_open : forall A, open A -> (mu A <= limn_einf (fun j => mu_ j A))%E.
Hypothesis upper_compact : forall K, compact K -> (limn_esup (fun j => mu_ j K) <= mu K)%E.
Hypothesis approach : forall e, 0 < e -> \forall j \near \oo,
  (forall x, F_ j x -> exists y, y \in F /\ mdist x y <= e) /\
  (forall y, y \in F -> exists x, F_ j x /\ mdist y x <= e).

Theorem menne_3_6_compact_moving_ball_containment (K : set X) :
  compact K -> K `<=` U [set` F] 1 ->
  \forall j \near \oo, K `<=` U (F_ j) 1.
Proof.
move=> compact_K included.
pose G : set R := [set r | 0 < r < 1].
have covers : K `<=` \bigcup_(r in G) U [set` F] r.
  move=> z Kz; have [x Fx close] := included z Kz.
  change (is_true (mdist x z < 1)) in close.
  pose r := (1+mdist x z)/2.
  have radius : r+r = 1+mdist x z by rewrite /r -splitr.
  have nonnegative := mdist_ge0 x z.
  have r0 : 0 < r by lra.
  have r1 : r < 1 by lra.
  exists r; first by apply/andP; split.
  exists x=> //; change (is_true (mdist x z < r)); lra.
have opens r : G r -> open (U [set` F] r).
  by move=> _; apply: bigcup_open=> x _; exact: metric_open_ball_open.
have [D D_G cover_D] := @compact_open_finite_cover X _ G (fun r => U [set` F] r) K compact_K opens covers.
have individual (r : D) : exists d : R, 0 < d /\ forall p, 0 < p < d -> val r+p <= 1.
  have in_range : 0 < val r < 1 := set_mem (D_G _ (valP r)).
  have r1 := (andP in_range).2.
  exists (1-val r); split.
  - by rewrite subr_gt0; exact: r1.
  - move=> p /andP[_ small].
    by rewrite -lerBrDl; exact: ltW small.
have [e [e0 bound]] := @finite_common_positive_radius_bound R D (fun r p => val r+p <= 1) individual.
have half : 0 < e/2 < e.
  have eE : e = e/2+e/2 := splitr e.
  by apply/andP; split; lra.
move: (@approach (e/2) (andP half).1); apply: filterS=> j [_ parts] z Kz.
have [r Dr in_union] := cover_D z Kz.
have r_le : r+e/2 <= 1 := bound (e/2) half (Sub r Dr : D).
exact: (@menne_3_6_moving_ball_union_inclusion R X [set` F] (F_ j) r 1 (e/2) r_le parts z in_union).
Qed.

Theorem menne_3_6_moving_ball_union_lower (p q : R) (b : \bar R) :
  0 < p -> p < q ->
  (\forall j \near \oo, (b <= mu_ j (U (F_ j) p))%E) ->
  (b <= mu (U [set` F] q))%E.
Proof.
move=> p0 pq bound.
pose t := (p+q)/2.
have tE : t+t = p+q by rewrite /t -splitr.
have pt : p < t by lra.
have tq : t < q by lra.
have gap : 0 < t-p by rewrite subr_gt0.
have cp : compact (C [set` F] t).
  rewrite bigcup_fset; apply: bigsetU_compact=> x _.
  exact: all_balls _ _ (ltW (lt_trans p0 pt)).
have C_U : C [set` F] t `<=` U [set` F] q.
  by move=> z [x Fx close]; exists x=> //; exact: le_lt_trans close tq.
apply: le_trans _ (measure_mono measure_mu C_U).
rewrite leNgt; apply/negP=> below.
have h := limn_esup_lt (le_lt_trans (@upper_compact _ cp) below).
have F_nat := @filter_filter nat \oo eventually_filter.
have common := @filterI nat \oo F_nat _ _
  (@filterI nat \oo F_nat _ _ h bound) (@approach _ gap).
have [j [[small large] [from_F_ _]]] := filter_ex common.
have inside : U (F_ j) p `<=` C [set` F] t.
  apply: subset_trans (@menne_3_6_moving_ball_union_inclusion R X (F_ j) [set` F] p t (t-p) _ from_F_) _.
  - by rewrite addrC subrK.
  - by move=> z [x Fx close]; exists x=> //; exact: ltW close.
have bound_C := le_trans large (measure_mono (measure_mu_ j) inside).
by move: (lt_le_trans small bound_C); rewrite ltxx.
Qed.

Theorem menne_3_6_moving_unit_ball_union_upper (b : \bar R) :
  (\forall j \near \oo, (mu_ j (U (F_ j) 1) <= b)%E) ->
  (mu (U [set` F] 1) <= b)%E.
Proof.
move=> bound; rewrite leNgt; apply/negP=> above.
have [p [/andP[p0 p1] lower]] :=
  @menne_3_6_ball_union_left_order_limit R X [set` F] mu 1 measure_mu radon_mu ltr01 b above.
have open_p : open (U [set` F] p).
  by apply: bigcup_open=> x _; exact: metric_open_ball_open.
have h := limn_einf_gt (lt_le_trans lower (@lower_open _ open_p)).
have gap : 0 < 1-p by rewrite subr_gt0.
have F_nat := @filter_filter nat \oo eventually_filter.
have common := @filterI nat \oo F_nat _ _
  (@filterI nat \oo F_nat _ _ h bound) (@approach _ gap).
have [j [[large small] [_ from_F]]] := filter_ex common.
have inside : U [set` F] p `<=` U (F_ j) 1.
  apply: (@menne_3_6_moving_ball_union_inclusion R X [set` F] (F_ j) p 1 (1-p))=> //.
  by rewrite addrC subrK.
have bound_p := le_trans (measure_mono (measure_mu_ j) inside) small.
by move: (lt_le_trans large bound_p); rewrite ltxx.
Qed.

Theorem menne_3_6_moving_ball_union_lower_at_radius (g : R^o -> R^o) (q : R) :
  continuous g -> 0 < q <= 1 ->
  (forall p, 0 < p <= 1 -> \forall j \near \oo, ((g p)%:E <= mu_ j (U (F_ j) p))%E) ->
  ((g q)%:E <= mu (U [set` F] q))%E.
Proof.
move=> continuous_g /andP[q0 q1] bound.
have K_compact : compact (C [set` F] q).
  by rewrite bigcup_fset; apply: bigsetU_compact=> x _; exact: all_balls _ _ (ltW q0).
have inside : U [set` F] q `<=` C [set` F] q.
  by move=> z [x Fx near]; exists x=> //; exact: ltW near.
have finite : mu (U [set` F] q) \is a fin_num.
  rewrite (@ge0_fin_numE R _ (measure_nonnegative measure_mu _)).
  exact: le_lt_trans (measure_mono measure_mu inside) (@radon_compact_finite R X mu radon_mu _ K_compact).
pose cap := fine (mu (U [set` F] q)).
rewrite -(fineK finite) lee_fin leNgt; apply/negP=> false_bound.
pose G := g @^-1` [set p : R^o | cap < p].
have open_G : open G := (@continuousP R^o R^o g).1 continuous_g _ (@open_gt R cap).
have near_q : nbhs (q:R^o) G by move: open_G; rewrite openE=> h; exact: h q false_bound.
have [d d0 close] := (metricType_numDomainType.nbhs_mdistP (q:real_line_metric R) _).1 near_q.
pose e := Num.min d q/2.
have min0 : 0 < Num.min d q by rewrite lt_min d0 q0.
have e0 : 0 < e by rewrite /e divr_gt0 ?ltr0n.
have et : e < Num.min d q by rewrite /e ltr_pdivrMr ?ltr0n //; lra.
move: et; rewrite lt_min=> /andP[ed eq].
pose p := q-e.
have p0 : 0 < p by rewrite /p subr_gt0.
have pq : p < q by rewrite /p ltrBlDr ltrDl.
have p1 : p <= 1 := le_trans (ltW pq) q1.
have near_point : mdist (q:real_line_metric R) p < d.
  by rewrite real_line_metric_distanceE /p opprB addrCA subrr addr0 ger0_norm ?ltW.
have above : cap < g p := close _ near_point.
have below := menne_3_6_moving_ball_union_lower p0 pq (bound p (andb_true_intro (conj p0 p1))).
by move: below; rewrite -(fineK finite) lee_fin leNgt above.
Qed.

End MultilayerMovingBallMass.
