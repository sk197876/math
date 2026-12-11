(** Allard (1972), end of the proof of 5.2(2)(b), p. 447.
    Open radial intervals and coordinate windows on the
    unit sphere give an intersection-stable basis of the
    punctured ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric InnerNormedTopology InnerNormalization
  HilbertFormCompactness NormMetric NormMetricJointScale
  EuclideanDistributionMeasureContext MetricSubsetBackground MetricClosedBalls
  RealMetricBackground EuclideanLebesgueHaar LinearInvariantRadon.
From Allard Require Import AllardRadialCumulativeMeasures.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Import numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PolarOpenBasis.
Variables (R : realType) (n : nat) (b : R).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation F := (real_norm_metric_space hN).
Local Notation S := (real_line_metric R).
Local Notation dir := (inner_normalize IP).
Local Notation A := [set x : X | 0 < N x < b].
Local Notation T := (@metric_subset R X A).
Local Notation inc := (set_val : T -> X).

Definition allard_polar_box (s t : R) (lower upper : 'I_n -> R) : set T :=
  [set x | (s < N (inc x) < t) /\ forall i, lower i < dir (inc x) i < upper i].

Lemma allard_direction_continuous (x : X) : x != 0 ->
  @continuous_at X X x dir.
Proof.
move=> x0.
have inv_continuous : @continuous_at X S x (fun y : X => (N y)^-1).
  apply: (@continuousV R X (fun y => N y) x).
  - by rewrite inner_norm_eq0.
  - exact: (@allard_base_radius_continuous R n x).
pose coord (y : X) : S * F := ((N y)^-1, (y : F)).
pose scale (p : S * F) := (p.1 *: p.2 : F).
have pair : @continuous_at X (S * F)%type x coord.
  exact: (@cvg_pair X S F (nbhs x) (nbhs ((N x)^-1 : S)) (nbhs (x : F))
    (nbhs_filter x) (nbhs_filter ((N x)^-1 : S)) (nbhs_filter (x : F))
    (fun y : X => (N y)^-1) (fun y : X => (y : F))
    inv_continuous (@euclidean_distribution_inner_to_norm R n x)).
have scaled := @continuous_comp X (S * F)%type F coord scale x pair
  (@real_norm_metric_joint_scale_continuous R E N hN (coord x)).
exact: (@continuous_comp X F X (scale \o coord) (fun y : F => (y : X)) x
  scaled (@euclidean_distribution_norm_to_inner R n (scale (coord x)))).
Qed.

Lemma allard_polar_box_open s t lower upper :
  open (allard_polar_box s t lower upper).
Proof.
have radial_open : open ((fun x : T => (N (inc x) : S)) @^-1` (`]s,t[%classic : set S)).
  apply: open_comp; last exact: interval_open.
  move=> x _; exact: (continuous_comp
    (@metric_subset_inclusion_continuous R X A x)
    (@allard_base_radius_continuous R n (inc x))).
have angular_open : open ((fun x : T => (dir (inc x) : X)) @^-1`
    [set y : X | forall i, lower i < y i < upper i]).
  apply: open_comp; last exact: euclidean_open_box_open.
  move=> x _; apply: continuous_comp (@metric_subset_inclusion_continuous R X A x) _.
  have /andP [pos_x _] : 0 < N (inc x) < b := set_valP x.
  apply: allard_direction_continuous.
  by move: pos_x; rewrite inner_norm_gt0.
have split_box : allard_polar_box s t lower upper =
    ((fun x : T => (N (inc x) : S)) @^-1` (`]s,t[%classic : set S)) `&`
    ((fun x : T => (dir (inc x) : X)) @^-1`
      [set y : X | forall i, lower i < y i < upper i]).
  by apply/seteqP; split=> x; rewrite /allard_polar_box /preimage /= in_itv.
by rewrite split_box; exact: openI radial_open angular_open.
Qed.

Lemma allard_polar_box_intersection s t s' t' lo hi lo' hi' :
  allard_polar_box s t lo hi `&` allard_polar_box s' t' lo' hi' =
    allard_polar_box (Num.max s s') (Num.min t t')
      (fun i => Num.max (lo i) (lo' i)) (fun i => Num.min (hi i) (hi' i)).
Proof.
apply/seteqP; split=> x.
- move=> [[/andP [xs xt] angular] [/andP [xs' xt'] angular']]; split.
    by rewrite gt_max lt_min xs xt xs' xt'.
  move=> i; have [l h] := andP (angular i); have [l' h'] := andP (angular' i).
  by rewrite gt_max lt_min l h l' h'.
- move=> [radial angular].
  have /andP [/andP [xs xs'] /andP [xt xt']] :
      ((s < N (inc x)) && (s' < N (inc x))) &&
      ((N (inc x) < t) && (N (inc x) < t')).
    by move: radial; rewrite gt_max lt_min.
  have one i : (lo i < dir (inc x) i < hi i) /\ (lo' i < dir (inc x) i < hi' i).
    have /andP [/andP [l l'] /andP [h h']] :
      ((lo i < dir (inc x) i) && (lo' i < dir (inc x) i)) &&
      ((dir (inc x) i < hi i) && (dir (inc x) i < hi' i)).
      by move: (angular i); rewrite gt_max lt_min.
    by rewrite l l' h h'.
  split; split.
  + by rewrite xs xt.
  + by move=> i; exact: (one i).1.
  + by rewrite xs' xt'.
  + by move=> i; exact: (one i).2.
Qed.

Theorem allard_polar_box_refines (O : set T) :
  open O -> forall x, O x -> exists s t lo hi,
    allard_polar_box s t lo hi x /\ allard_polar_box s t lo hi `<=` O.
Proof.
move=> open_O x Ox.
have [e e0 inside] := (metricType_numDomainType.nbhs_mdistP x O).1
  (open_nbhs_nbhs (conj open_O Ox)).
have /andP [rx0 rxb] : 0 < N (inc x) < b := set_valP x.
have b0 := lt_trans rx0 rxb.
pose radius := N (inc x).
pose d := e / (2 * (b + 1) * n.+1%:R).
have b1 : 0 < b+1 by lra.
have two0 : 0 < (2:R) by rewrite ltr0n.
have successor0 : 0 < (n.+1%:R:R) by rewrite ltr0n.
have denominator0 : 0 < 2 * (b + 1) * n.+1%:R :=
  mulr_gt0 (mulr_gt0 two0 b1) successor0.
have d0 : 0 < d by rewrite /d divr_gt0.
exists (radius-d), (radius+d), (fun i => dir (inc x) i-d), (fun i => dir (inc x) i+d).
split.
  split.
  - change (is_true (radius-d < radius < radius+d)).
    by apply/andP; split; lra.
  - move=> i; apply/andP; split; lra.
move=> y [/andP [rylo ryhi] angular_y].
have /andP [ry0 ryb] : 0 < N (inc y) < b := set_valP y.
have nonzero_x : inc x != 0 by move: rx0; rewrite inner_norm_gt0.
have nonzero_y : inc y != 0 by move: ry0; rewrite inner_norm_gt0.
have radius_bound : `|radius - N (inc y)| < d.
  rewrite ltr_norml; apply/andP; split; lra.
have direction_bound : N (dir (inc x)-dir (inc y)) <= n%:R*d.
  rewrite -inner_norm_topologyE.
  apply: le_trans (@euclidean_norm_coordinate_sum R n (dir (inc x)-dir (inc y))) _.
  have sum_bound : \sum_(i : 'I_n) `|(dir (inc x)-dir (inc y)) i| <= \sum_(i : 'I_n) d.
    apply: ler_sum=> i _; have [lo hi] := andP (angular_y i).
    change (is_true (dir (inc x) i-d < dir (inc y) i)) in lo.
    change (is_true (dir (inc y) i < dir (inc x) i+d)) in hi.
    have coordinate_difference (v w : E) : (v-w) i = v i-w i by rewrite !ffunE.
    rewrite coordinate_difference.
    by rewrite ler_norml; apply/andP; split; lra.
  by rewrite sumr_const card_ord -mulr_natl in sum_bound.
have diff : inc x-inc y = radius *: (dir (inc x)-dir (inc y)) +
    (radius-N (inc y)) *: dir (inc y).
  rewrite scalerBr scalerBl addrA subrK /radius.
  by rewrite !(inner_normalizeK IP).
have dist_bound : mdist x y <= radius*(n%:R*d) + d.
  rewrite metric_subset_distanceE inner_metric_distanceE diff.
  apply: le_trans (inner_norm_triangle IP _ _) _.
  rewrite [N (radius *: _)]inner_normZ [N ((radius-N (inc y)) *: _)]inner_normZ.
  rewrite (ger0_norm (ltW rx0)) (inner_normalize_norm IP nonzero_y) mulr1.
  exact: lerD (ler_wpM2l (ltW rx0) direction_bound) (ltW radius_bound).
have num_bound : radius*(n%:R*d)+d < e.
  have nd0 : 0 <= n%:R*d by rewrite mulr_ge0 ?ler0n ?ltW.
  have first := ler_wpM2r nd0 (ltW rxb).
  apply: le_lt_trans (lerD first (lexx d)) _.
  have expanded : b*(n%:R*d)+d = (b*n%:R+1)*d by ring.
  rewrite expanded /d mulrA ltr_pdivrMr //.
  have n0 : 0 <= (n%:R : R) by exact: ler0n.
  rewrite [e * _]mulrC (ltr_pM2r e0) -subr_gt0.
  have -> : 2*(b+1)*n.+1%:R-(b*n%:R+1) = b*n%:R+2*b+2*n%:R+1.
    by rewrite -[n.+1%:R]natr1; ring.
  apply: ltr_pwDr ltr01 _.
  exact: addr_ge0 (addr_ge0 (mulr_ge0 (ltW b0) n0) (mulr_ge0 (ltW two0) (ltW b0))) (mulr_ge0 (ltW two0) n0).
exact: inside y (le_lt_trans dist_bound num_bound).
Qed.

End PolarOpenBasis.
