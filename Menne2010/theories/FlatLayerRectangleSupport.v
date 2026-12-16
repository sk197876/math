(** Menne (2010), proof of 3.1, p. 379.
    In a product box the varifold support is exactly the union
    of horizontal slices above the positive transverse atoms. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  NormMetric RealNormUP HilbertFormCompactness MetricClosedBalls
  EuclideanClosedBallCompact EuclideanDistributionMeasureContext
  EuclideanLebesgueDimensions EuclideanClosedBallVolume MetricDensities
  MeasureUP MeasureBasic MeasureAlmostBasic MeasureSupportUP MeasureSupport MeasureSupportLaws.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FlatLayerRectangleSupport.
Variables (R : realType) (k l : nat).
Local Notation P n := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space (P (k+l))).
Local Notation F n := (real_norm_metric_space (inner_norm_real_norm (P n))).
Local Notation L := (@euclidean_lebesgue_measure R k).
Variables (mu : set X -> \bar R) (nu : set (F l) -> \bar R).
Variables (p : X -> F k) (q : X -> F l) (A : set (F k)) (B : set (F l)).
Hypotheses (measure_mu : is_measure mu) (measure_nu : is_measure nu).
Hypothesis squared_distance : forall x y : X, (mdist x y)^+2 =
  (mdist (p x) (p y))^+2 + (mdist (q x) (q y))^+2.
Hypothesis rectangles : forall C D, compact C -> compact D -> C `<=` A -> D `<=` B ->
  mu ((p @^-1` C) `&` (q @^-1` D)) = (L C*nu D)%E.
Local Notation atoms := [set y : F l | exists i : nat, (0 < i)%N /\ nu [set y] = (i%:R)%:E].
Local Notation cb Y a r := (@metric_closed_ball R Y a r).

Theorem menne_flat_layer_rectangle_support (z : X) :
  open A -> open B -> A (p z) -> B (q z) ->
  closed atoms -> nu (B `\` atoms) = 0%E ->
  measure_support mu z <-> atoms (q z).
Proof.
move=> open_A open_B pz_A qz_B closed_atoms concentration.
have compact_ball j (x : F j) r : compact (cb (F j) x r).
  have h := continuous_compact (continuous_subspaceT (@euclidean_distribution_inner_to_norm R j))
    (@euclidean_closed_metric_ball_compact R j x r).
  have same : (fun y : inner_metric_space (P j) => (y : F j)) @`
      (cb (inner_metric_space (P j)) x r) = cb (F j) x r.
    by apply/seteqP; split=> y; [move=> [w hw <-]; exact: hw | move=> hy; exists y].
  by rewrite same in h.
have [a a0 A_ball] := (proj1 (metricType_numDomainType.nbhs_mdistP (p z) A))
  (open_nbhs_nbhs (conj open_A pz_A)).
have min_left (u v : R) : Num.min u v <= u by rewrite ge_min lexx.
have min_right (u v : R) : Num.min u v <= v by rewrite ge_min lexx orbT.
have small_product d C D :
    0 < d -> C `<=` cb (F k) (p z) (d/3) -> D `<=` cb (F l) (q z) (d/3) ->
    (p @^-1` C) `&` (q @^-1` D) `<=` [set x : X | mdist z x < d].
  move=> d0 sub_C sub_D x [hx hy].
  have d3 : 0 <= d/3 by rewrite divr_ge0 ?ltW ?ler0n.
  have p_bound := sub_C (p x) hx.
  have q_bound := sub_D (q x) hy.
  have p_square : (mdist (p z) (p x))^+2 <= (d/3)^+2.
    by rewrite (ler_sqr (mdist_ge0 (p z) (p x)) d3).
  have q_square : (mdist (q z) (q x))^+2 <= (d/3)^+2.
    by rewrite (ler_sqr (mdist_ge0 (q z) (q x)) d3).
  change (mdist z x < d).
  rewrite -(ltr_sqr (mdist_ge0 z x) (ltW d0)) squared_distance.
  apply: le_lt_trans (lerD p_square q_square) _.
  have -> : (d/3)^+2+(d/3)^+2 = (2/9)*d^+2 by field; rewrite ?pnatr_eq0.
  have dsq : 0 < d^+2 by rewrite exprn_gt0.
  by rewrite -[X in _ < X]mul1r (ltr_pM2r dsq) ltr_pdivrMr ?ltr0n // mul1r ltr_nat.
split; last first.
- move=> [i [i0 positive_mass]].
  apply: (proj2 (measure_support_positive_neighborhood measure_mu (measure_support_specification mu) z)).
  move=> W open_W z_W.
  have [d d0 ball_W] := (proj1 (metricType_numDomainType.nbhs_mdistP z W))
    (open_nbhs_nbhs (conj open_W z_W)).
  pose e := (Num.min a d)/3.
  have ad0 : 0 < Num.min a d by rewrite lt_min a0 d0.
  have e0 : 0 < e by rewrite /e; apply: divr_gt0 ad0 _; rewrite ltr0n.
  have e_small u : Num.min a d <= u -> e < u.
    move=> bound; apply: lt_le_trans _ bound.
    rewrite /e ltr_pdivrMr ?ltr0n // -[X in X < _]mulr1.
    rewrite (ltr_pM2l ad0); exact: ltr1n.
  pose C := cb (F k) (p z) e.
  pose D := [set q z].
  have C_A : C `<=` A.
    move=> x hx; apply: A_ball.
    exact: le_lt_trans hx (@e_small a (min_left a d)).
  have D_B : D `<=` B by move=> y ->.
  have C_d : C `<=` cb (F k) (p z) (d/3).
    move=> x hx; apply: le_trans hx _.
    by apply: ler_wpM2r _ (min_right a d); rewrite invr_ge0 ler0n.
  have D_d : D `<=` cb (F l) (q z) (d/3).
    by move=> y ->; rewrite /metric_closed_ball /= mdistxx divr_ge0 ?ltW ?ler0n.
  have inside_W := subset_trans (@small_product d C D d0 C_d D_d) ball_W.
  have lower := @measure_mono R X mu measure_mu _ W inside_W.
  rewrite (@rectangles C D (compact_ball _ _ _) (@compact_set1 (F l) (q z)) C_A D_B)
    /D positive_mass in lower.
  have positive_C : (0 < L C)%E.
    rewrite (@euclidean_closed_ball_normalized_volume R k (p z) e (ltW e0)) lte_fin.
    exact: (@metric_ball_density_denominator_positive R k e e0).
  have positive_i : (0 < (i%:R : R)%:E)%E by rewrite lte_fin ltr0n.
  exact: lt_le_trans (mule_gt0 positive_C positive_i) lower.
- move=> in_support.
  case: (pselect (atoms (q z)))=> // not_atom.
  exfalso.
  have open_bad : open (B `\` atoms) := openI open_B (closed_openC closed_atoms).
  have z_bad : (B `\` atoms) (q z) by split.
  have [b b0 B_ball] := (proj1 (metricType_numDomainType.nbhs_mdistP (q z) (B `\` atoms)))
    (open_nbhs_nbhs (conj open_bad z_bad)).
  pose d := (Num.min a b)/2.
  have ab0 : 0 < Num.min a b by rewrite lt_min a0 b0.
  have d0 : 0 < d by rewrite /d; apply: divr_gt0 ab0 _; rewrite ltr0n.
  have small u : Num.min a b <= u -> d < u.
    move=> bound; apply: lt_le_trans _ bound.
    rewrite /d ltr_pdivrMr ?ltr0n // -[X in X < _]mulr1.
    rewrite (ltr_pM2l ab0); exact: ltr1n.
  pose C := cb (F k) (p z) d.
  pose D := cb (F l) (q z) d.
  have C_A : C `<=` A by move=> x hx; apply: A_ball; exact: le_lt_trans hx (@small a (min_left a b)).
  have D_bad : D `<=` B `\` atoms by move=> y hy; apply: B_ball; exact: le_lt_trans hy (@small b (min_right a b)).
  have D_B : D `<=` B by move=> y hy; exact: (D_bad y hy).1.
  have null_D := @measure_null_subset R (F l) nu measure_nu D (B `\` atoms) D_bad concentration.
  have null_box : mu ((p @^-1` C) `&` (q @^-1` D)) = 0%E.
    by rewrite (@rectangles C D (compact_ball _ _ _) (compact_ball _ _ _) C_A D_B) null_D mule0.
  pose W := [set x : X | mdist z x < d].
  have W_box : W `<=` (p @^-1` C) `&` (q @^-1` D).
    move=> x hx.
    have bound : (mdist z x)^+2 <= d^+2 by rewrite (ler_sqr (mdist_ge0 z x) (ltW d0)); exact: ltW hx.
    rewrite squared_distance in bound; split.
    + change (mdist (p z) (p x) <= d).
      rewrite -(ler_sqr (mdist_ge0 (p z) (p x)) (ltW d0)).
      by apply: le_trans _ bound; rewrite lerDl sqr_ge0.
    + change (mdist (q z) (q x) <= d).
      rewrite -(ler_sqr (mdist_ge0 (q z) (q x)) (ltW d0)).
      by apply: le_trans _ bound; rewrite lerDr sqr_ge0.
  have null_W := @measure_null_subset R X mu measure_mu W _ W_box null_box.
  have z_W : W z by rewrite /W /= mdistxx.
  exact: (proj1 (measure_support_neighborhood_law (measure_support_specification mu) z)
    in_support W (@metric_open_ball_open R X z d) z_W null_W).
Qed.

End FlatLayerRectangleSupport.
