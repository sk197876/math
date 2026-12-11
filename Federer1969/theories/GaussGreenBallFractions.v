(** Federer (1969), 4.5.4 and 4.5.6, pp. 477 and 479. The relative
    Lebesgue volume of a measurable set in a centred ball is continuous
    in its positive radius. Positive upper densities on both sides
    give arbitrarily small balls where both portions have fixed volume. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology num_normedtype
  pseudometric_normed_Zmodule normed_module realfun lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric RealMetricBackground MetricClosedBalls MetricDensities
  EuclideanLebesgueDimensions EuclideanClosedBallVolume EuclideanBallVolume
  MeasureUP MeasureBasic MeasureRestriction PositiveRadiusLimits
  PositiveRadiusLimitBounds
  SubgraphCoreBallVolumeRadius.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenBallFractions.
Variable R : realType.
Variable n : nat.
Hypothesis hn : (0 < n)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation alpha := (@euclidean_unit_ball_volume R n).
Local Notation V := (@subgraph_core_restricted_radius_volume R n).

(** Source for [gauss_green_ball_fraction]: the radius fraction in
    Federer 4.5.4, p. 477, and 4.5.6, p. 479. It is considered at
    positive radii, where the normalizing volume is nonzero. *)
Definition gauss_green_ball_fraction (A : set X) (a : X) (r : R) :=
  V A a r / (alpha * r ^+ n).

Local Notation f := gauss_green_ball_fraction.

(** Source for [gauss_green_ball_fraction_density]: the fraction is
    precisely the ball density of the Lebesgue measure restricted to A. *)
Lemma gauss_green_ball_fraction_density (A : set X) (a : X) (r : R) :
  0 < r ->
  metric_ball_density n (measure_restrict L A) a r = (f A a r)%:E.
Proof.
move=> hr; rewrite /metric_ball_density /measure_restrict /f
  (@subgraph_core_restricted_radius_volume_actual R n hn A a r).
by rewrite inver (gt_eqF (metric_ball_density_denominator_positive n hr))
  -EFinM.
Qed.

(** Source for [gauss_green_ball_fraction_complement]: the two
    fractions in Federer 4.5.6, p. 479, sum to one. *)
Lemma gauss_green_ball_fraction_complement (A : set X) (a : X) (r : R) :
  measure_measurable L A -> 0 < r -> f A a r + f (~` A) a r = 1.
Proof.
move=> hA hr.
have hSplit := hA (metric_closed_ball a r).
change (L (metric_closed_ball a r) =
  L (metric_closed_ball a r `&` A) +
  L (metric_closed_ball a r `&` ~` A))%E in hSplit.
rewrite (setIC (metric_closed_ball a r) A)
  (setIC (metric_closed_ball a r) (~` A))
  !(@subgraph_core_restricted_radius_volume_actual R n hn)
  euclidean_closed_ball_normalized_volume ?ltW // -EFinD in hSplit.
have h := EFin_inj hSplit.
have hDen : alpha * r ^+ n != 0.
  by rewrite (gt_eqF (metric_ball_density_denominator_positive n hr)).
by rewrite /f -mulrDl -h divff.
Qed.

(** Source for [gauss_green_ball_fraction_intermediate]: the
    intermediate-value choice on a positive compact radius interval,
    used in Federer 4.5.4, p. 477, and 4.5.6, p. 479. *)
Lemma gauss_green_ball_fraction_intermediate (A : set X) (a : X) (l u t : R) :
  0 < l -> l <= u ->
  Num.min (f A a l) (f A a u) <= t <= Num.max (f A a l) (f A a u) ->
  exists r : R, l <= r <= u /\ f A a r = t.
Proof.
move=> hl hlu ht.
pose denom (r : R^o) : R^o := alpha * (Num.max l r) ^+ n.
pose ratio (r : R^o) : R^o := V A a r / denom r.
have hMax : continuous (fun r : R^o => (Num.max l r : R^o)).
  move=> r; apply: continuous_max; [exact: cvg_cst | exact: cvg_id].
have hPow : continuous (fun r : R^o => (r ^+ n : R^o)).
  exact: exprn_continuous.
have hDenom : continuous denom.
  move=> r; apply: (@continuousM R R^o (fun _ => alpha)
    (fun s => (Num.max l s) ^+ n) r); first exact: cst_continuous.
  exact: continuous_comp (hMax r) (hPow (Num.max l r)).
have hPos r : 0 < denom r.
  apply: metric_ball_density_denominator_positive.
  by rewrite lt_max hl.
have hRatio : continuous ratio.
  move=> r; apply: (@continuousM R R^o (V A a) (fun s => (denom s)^-1) r).
  - exact: (@subgraph_core_restricted_radius_volume_continuous R n hn A a r).
  apply: (@continuousV R R^o denom r); last exact: hDenom r.
  by rewrite (gt_eqF (hPos r)).
have e r : l <= r -> ratio r = f A a r.
  by move=> hr; rewrite /ratio /denom /f max_r.
rewrite -(e l (lexx l)) -(e u hlu) in ht.
have [r hr hValue] := @IVT R ratio l u t hlu (continuous_subspaceT hRatio) ht.
have hBounds : l <= r <= u := hr.
exists r; split; first exact hBounds.
by rewrite -(e r (andP hBounds).1).
Qed.

(** Source for [gauss_green_ball_fraction_upper_witness]: a strict
    upper density bound gives a witness below every positive radius,
    as in Federer 4.5.6, p. 479. *)
Lemma gauss_green_ball_fraction_upper_witness (A : set X) (a : X) (t d : R) :
  0 < d -> (t%:E < upper_metric_density n (measure_restrict L A) a)%E ->
  exists r : R, 0 < r < d /\ t < f A a r.
Proof.
move=> hd hUpper.
apply: contrapT => hNo.
have hBound r : 0 < r < d ->
    (metric_ball_density n (measure_restrict L A) a r <= t%:E)%E.
  move=> hr; rewrite gauss_green_ball_fraction_density ?(andP hr).1 // lee_fin.
  rewrite leNgt; apply/negP=> h;
  exact: hNo (ex_intro _ r (conj hr h)).
have h := positive_radius_upper_eventual_bound hd hBound.
by move: hUpper; rewrite /upper_metric_density ltNge h.
Qed.

(** Source for [gauss_green_ball_fraction_level_radii]: the common
    radius bound and equality of the level fraction in 4.5.4, p. 477.
    Finite total Lebesgue measure makes the fraction strictly below t
    at a sufficiently large radius, uniformly in the centre. *)
Theorem gauss_green_ball_fraction_level_radii (A : set X) (t : R) :
  measure_measurable L A -> (L A < +oo)%E -> 0 < t ->
  (forall x, A x ->
    (t%:E < upper_metric_density n (measure_restrict L A) x)%E) ->
  exists K : R, 0 < K /\ forall x, A x -> exists r : R,
    0 < r /\ r <= K /\
    L (A `&` metric_closed_ball x r) = (t * (alpha * r ^+ n))%:E.
Proof.
move=> hA hFinite ht hUpper.
have hm := euclidean_lebesgue_is_measure R n.
have hFin : L A \is a fin_num.
  by rewrite (ge0_fin_numE (measure_nonnegative hm A)).
pose m := fine (L A).
have eM : L A = m%:E by rewrite /m fineK.
have hm0 : 0 <= m := fine_ge0 (measure_nonnegative hm A).
have ha : 0 < alpha := (euclidean_unit_ball_volumeE R n).2.
pose d := t * alpha.
have hd : 0 < d := mulr_gt0 ht ha.
pose K := 1 + m / d.
have hK1 : 1 <= K by rewrite /K lerDl divr_ge0 // ltW.
have hK : 0 < K := lt_le_trans ltr01 hK1.
have hPower : K <= K ^+ n.
  have hp := @ler_weXn2l R K hK1 1%N n hn.
  by rewrite expr1 in hp.
have hBig : m < t * (alpha * K ^+ n).
  rewrite mulrA -/d.
  apply: lt_le_trans _ (ler_wpM2l (ltW hd) hPower).
  have hd0 : d != 0 by rewrite (gt_eqF hd).
  by rewrite /K mulrDr mulr1 [d * (m / d)]mulrC (divfK hd0) ltrDr.
exists K; split; first exact hK.
move=> x hx.
have hVol := @measure_mono R _ L hm (A `&` metric_closed_ball x K) A
  (fun _ hx' => hx'.1).
rewrite (@subgraph_core_restricted_radius_volume_actual R n hn A x K)
  eM lee_fin in hVol.
have hSmall : f A x K < t.
  have hDenK : 0 < alpha * K ^+ n :=
    metric_ball_density_denominator_positive n hK.
  rewrite /f (ltr_pdivrMr _ _ hDenK).
  exact: le_lt_trans hVol hBig.
have [l [/andP [hl hlK] hHigh]] :=
  gauss_green_ball_fraction_upper_witness hK (hUpper x hx).
have hBounds : Num.min (f A x l) (f A x K) <= t <= Num.max (f A x l) (f A x K).
  by rewrite ge_min le_max (ltW hHigh) (ltW hSmall) orbT.
have [r [/andP [hlr hrK] er]] :=
  gauss_green_ball_fraction_intermediate hl (ltW hlK) hBounds.
have hr := lt_le_trans hl hlr.
exists r; split; first exact hr.
split; first exact hrK.
have hDen := metric_ball_density_denominator_positive n hr.
have e : V A x r = t * (alpha * r ^+ n).
  by rewrite -er /f divfK // (gt_eqF hDen).
by rewrite (@subgraph_core_restricted_radius_volume_actual R n hn A x r) e.
Qed.

(** Source for [gauss_green_ball_fractions_mixed]: if both upper
    n-densities exceed q with q < 1/2, there are arbitrarily small
    balls in which both portions have relative volume at least q.
    This is the choice of p in Federer 4.5.6, p. 479. *)
Theorem gauss_green_ball_fractions_mixed (A : set X) (a : X) (q : R) :
  measure_measurable L A -> 0 < q < 1 / 2 ->
  (q%:E < upper_metric_density n (measure_restrict L A) a)%E ->
  (q%:E < upper_metric_density n (measure_restrict L (~` A)) a)%E ->
  forall d : R, 0 < d -> exists r : R, 0 < r < d /\
    q <= f A a r /\ q <= f (~` A) a r.
Proof.
move=> hA /andP [hq hHalf] hUpper hOther d hd.
have [r [hr hR]] := gauss_green_ball_fraction_upper_witness hd hUpper.
have [s [hs hS]] := gauss_green_ball_fraction_upper_witness hd hOther.
have er := @gauss_green_ball_fraction_complement A a r hA (andP hr).1.
have es := @gauss_green_ball_fraction_complement A a s hA (andP hs).1.
case: (leP q (f (~` A) a r)) => hR'.
  by exists r; split=> //; split; [exact: ltW hR|].
case: (leP q (f A a s)) => hS'.
  by exists s; split=> //; split=> //; exact: ltW hS.
have hfR : 1 / 2 < f A a r by clear -hHalf hR' er; lra.
have hfS : f A a s < 1 / 2 := lt_trans hS' hHalf.
pose l := Num.min r s.
pose u := Num.max r s.
have hl : 0 < l by rewrite /l lt_min (andP hr).1 (andP hs).1.
have hu : u < d by rewrite /u gt_max (andP hr).2 (andP hs).2.
have hlu : l <= u by rewrite /l /u ge_min le_max lexx.
have hBounds : Num.min (f A a l) (f A a u) <= 1 / 2 <=
    Num.max (f A a l) (f A a u).
  case: (leP r s) => hOrder.
  - by rewrite /l /u (min_l hOrder) (max_r hOrder) ge_min le_max
      (ltW hfS) (ltW hfR) !orbT.
  by rewrite /l /u (min_r (ltW hOrder)) (max_l (ltW hOrder)) ge_min le_max
    (ltW hfS) (ltW hfR) ?orbT.
have [t [/andP [htl htu] ht]] :=
  gauss_green_ball_fraction_intermediate hl hlu hBounds.
have ht0 := lt_le_trans hl htl.
have e := @gauss_green_ball_fraction_complement A a t hA ht0.
exists t; split.
  by apply/andP; split; [exact ht0|exact: le_lt_trans htu hu].
rewrite ht in e *; split; clear -hHalf e; lra.
Qed.
End GaussGreenBallFractions.
