(** Federer (1969), 4.5.6, pp. 478–479. The characteristic
    truncation on a fixed ball has a uniformly bounded contribution
    from the boundary sphere. The bound follows from the volume of
    the positive radial shell. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric MetricClosedBalls EuclideanClosedBallVolume
  EuclideanLebesgueDimensions
  EuclideanBallVolume MeasureUP MeasureBasic BorelRegularMeasureUP
  TopologicalBorel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [gauss_green_shell_power_increment]: the
    elementary power estimate in the volume slope at a fixed sphere.
    The nonzero ambient degree is j+1. *)
Lemma gauss_green_shell_power_increment (R : realType) (r w : R) :
  0 <= r -> 0 < w < 1 -> forall j : nat,
  (r+w)^+j.+1 - r^+j.+1 <= (j.+1%:R : R) * w * (r+1)^+j.
Proof.
move=> hr /andP [hw hw1] j.
have hrw : 0 <= r+w := addr_ge0 hr (ltW hw).
have hR : 0 <= r+1 := addr_ge0 hr ler01.
have hUpper : r+w <= r+1 by rewrite lerD2l ltW.
have hUpperR : r <= r+1 by rewrite lerDl.
elim: j => [|j IH].
- rewrite !expr1 expr0 mul1r mulr1; lra.
have he : (r+w)^+j.+2 - r^+j.+2 =
    (r+w)*((r+w)^+j.+1-r^+j.+1) + w*r^+j.+1.
  rewrite !(exprSr _ j.+1).
  ring.
rewrite he.
have hc : 0 <= (j.+1%:R : R) * w * (r+1)^+j.
  exact: mulr_ge0 (mulr_ge0 (ler0n R j.+1) (ltW hw)) (exprn_ge0 _ hR).
apply: le_trans (lerD (ler_wpM2l hrw IH) (ler_wpM2l (ltW hw)
  (lerXn2r j.+1 hr hR hUpperR))) _.
apply: le_trans (lerD (ler_wpM2r hc hUpper) (lexx _)) _.
have eUpper : (r+1)*((j.+1%:R : R)*w*(r+1)^+j) + w*(r+1)^+j.+1 =
    (j.+2%:R : R)*w*(r+1)^+j.+1.
  rewrite -natr1 !(exprSr _ j).
  ring.
by rewrite eUpper.
Qed.

(** Source for [gauss_green_shell_volume_bound]: the Euclidean
    shell slope furnishing the top-dimensional truncation estimate
    for 4.5.6, pp. 478–479. *)
Lemma gauss_green_shell_volume_bound (R : realType) j
    (a : inner_metric_space (@euclidean_inner_productP R j.+1)) (r w : R) :
  0 <= r -> 0 < w < 1 ->
  (euclidean_lebesgue_measure j.+1
    (metric_closed_ball a (r+w) `\` metric_closed_ball a r) <=
    (euclidean_unit_ball_volume R j.+1 * (j.+1%:R : R) * (r+1)^+j * w)%:E)%E.
Proof.
move=> hr hW.
have hw := (andP hW).1.
pose L := @euclidean_lebesgue_measure R j.+1.
pose XT := [the metricType R of inner_metric_space (@euclidean_inner_productP R
  j.+1)].
pose K := @metric_closed_ball R XT a r.
pose B := @metric_closed_ball R XT a (r+w).
pose alpha := euclidean_unit_ball_volume R j.+1.
have hm := euclidean_lebesgue_is_measure R j.+1.
have hK : measure_measurable L K.
  apply: (@borel_regular_borel_measurable R XT L hm
    (euclidean_lebesgue_borel_regular R j.+1) K).
  apply: (@closed_borel_set XT K).
  exact: (@metric_closed_ball_closed R XT a r).
have hSub : K `<=` B by move=> x hx; apply: le_trans hx _; rewrite lerDl (ltW
  hw).
have eInt : B `&` K = K by apply/seteqP; split=> x; [move=> [_]|move=>
  hx; split; first exact: hSub x hx].
have hSplit := hK B.
have hrw : 0 <= r+w := addr_ge0 hr (ltW hw).
have eB : L B = (alpha * (r+w)^+j.+1)%:E :=
  @euclidean_closed_ball_normalized_volume R j.+1 a (r+w) hrw.
have eK : L K = (alpha * r^+j.+1)%:E :=
  @euclidean_closed_ball_normalized_volume R j.+1 a r hr.
have hSFin : (L (B `\` K) < +oo)%E.
  have hMono := @measure_mono R _ L hm (B `\` K) B (fun _ hx => hx.1).
  apply: le_lt_trans hMono _.
  change (is_true (L B < +oo)%E).
  by rewrite eB ltry.
pose s := fine (L (B `\` K)).
have eS : L (B `\` K) = s%:E.
  apply/esym/fineK; by rewrite (ge0_fin_numE (measure_nonnegative hm _)).
rewrite eInt eS eK eB -EFinD in hSplit.
have hs := EFin_inj hSplit.
have eDiff : L (B `\` K) = (alpha*((r+w)^+j.+1-r^+j.+1))%:E.
  rewrite eS mulrBr.
  congr (_%:E).
  lra.
change (is_true (L (B `\` K) <= (alpha * (j.+1%:R : R) * (r+1)^+j * w)%:E)%E).
rewrite eDiff lee_fin.
have hp := gauss_green_shell_power_increment hr hW j.
have ha : 0 <= alpha := ltW (euclidean_unit_ball_volumeE R j.+1).2.
have h := ler_wpM2l ha hp.
have eBound : alpha * ((j.+1%:R : R) * w * (r+1)^+j) =
    alpha * (j.+1%:R : R) * (r+1)^+j * w by ring.
by rewrite -eBound.
Qed.
