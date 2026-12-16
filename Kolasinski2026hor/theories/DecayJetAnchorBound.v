(** Kolasiński, Lemma 10.5, equation (jet-bounded).
    The dyadic chain ends in [r1/4,r1). Use pinning at
    order zero and the sixteenth-ball estimates at positive orders. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormRegularity ContinuousMultilinearSealed ContinuousMultilinearZero
  RegularityStatement RegularityJetPartials CoveringFamilyUP MetricClosedBalls HoStatement HoScaledNormLaws.
From MK2 Require Import DecayJetSolutionPartials AreaSchauderFinalEstimate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetAnchorBound.
Variables (R : realType) (m l : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation JP := (@euclidean_inner_productP R l).
Local Notation T := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation NY := (inner_norm JP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GY := (inner_norm_real_norm JP).
Local Notation U r := ([set x : T | NX (x-0) < r]).
Local Notation B r := (@metric_open_ball R T (0%R:T) r).
Local Notation K r := (@metric_closed_ball R T (0%R:T) r).
Local Notation ZN j := (@ContinuousMultilinear.norm R j X Y NX NY GX GY).
Local Notation laws j := (@ContinuousMultilinear.laws R j X Y NX NY GX GY).
Local Notation JM j := (@ho_jet_metric R m l j).
Local Notation J r f j := (@regularity_jet R m Y _ JP (U r) f j).

Local Lemma ball_norm_ball r : B r=U r.
Proof. by apply/seteqP; split=> x; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE. Qed.

Theorem mk2_10_5_outer_scale_jet_bound (v : R -> X -> Y) (r1 M H : R) (q : nat) :
  0 < r1 -> 0 <= M -> 0 <= H ->
  (forall s, r1/4 <= s < r1 -> norm_class_all_orders GX GY (U (32*s)) (v (32*s))) ->
  (forall s, r1/4 <= s < r1 ->
    (mk2_7_6_sixteenth_ball_sum (v (32*s)%R) (0%R:T) (32*s)%R q.+2 <= M%:E)%E) ->
  (forall s x, r1/4 <= s < r1 -> K (4*s) x -> NY (v (32*s) x) <= H*s) ->
  exists M', 0 <= M' /\
  forall s j x, r1/4 <= s < r1 -> (j <= q)%N -> K (s/2) x ->
    ZN j (J (32*s) (v (32*s)) j x) <= M'.
Proof.
move=> r10 M0 H0 smooth sizes pinning.
pose L := 1+4/r1.
have f0 : 0 < r1/4 by rewrite divr_gt0 ?ltr0n.
have L1 : 1 <= L by rewrite /L lerDl divr_ge0 ?ler0n ?ltW.
pose M' := H*r1+M*L^+q.
exists M'; split.
  exact: (addr_ge0 (mulr_ge0 H0 (ltW r10)) (mulr_ge0 M0 (exprn_ge0 _ (le_trans ler01 L1)))).
move=> s j x /[dup] anchor /andP[lo hi] jq near.
pose r := 32*s.
have s0 := lt_le_trans f0 lo.
have r0 : 0 < r by rewrite /r mulr_gt0 ?ltr0n.
have half_s : s/2 <= s.
  by rewrite ler_pdivrMr ?ltr0n // -[leLHS]mulr1 ler_pM2l ?ler1n.
have two_s : s <= 2*s by rewrite -{1}(mul1r s) ler_pM2r ?ler1n.
have r16 : r/16 = 2*s by rewrite /r; field.
have half : s/2 <= r/16 by rewrite r16; exact: le_trans half_s two_s.
have Kx : K (r/16) x by exact: le_trans near half.
have in_r : U r x.
  have middle : r/16 < r by rewrite ltr_pdivrMr ?ltr0n // -{1}(mulr1 r) ltr_pM2l ?ltr1n.
  have norm_bound : NX (x-0) <= r/16.
    by move: Kx; rewrite /metric_closed_ball /mkset metric_sym inner_metric_distanceE.
  exact: (le_lt_trans norm_bound middle).
case: j jq=> [|i] jq.
- rewrite (continuous_multilinear_zero_norm GY (laws 0%N)).
  have actual := @regularity_jet_actual R m Y _ JP (U r) (v r) 0%N x (smooth s anchor 0%N) in_r.
  rewrite actual.2.
  have wide : K (4*s) x.
    apply: le_trans near _.
    apply: le_trans half_s _.
    by rewrite -{1}(mul1r s) ler_pM2r ?ler1n.
  apply: le_trans (pinning s x anchor wide) _.
  apply: le_trans (@ler_wpM2l R H H0 _ _ (ltW hi)) _.
  by rewrite /M' lerDl mulr_ge0 ?exprn_ge0 ?(le_trans ler01 L1).
have order : (1 <= i.+1 <= q.+2)%N.
  by rewrite ltn0Sn (leq_trans jq (leq_trans (leqnSn q) (leqnSn q.+1))).
have one := @mk2_10_5_jet_term_of_sixteenth_ball_sum R m l (v r) r i.+1 q.+2 r0 order.
rewrite ball_norm_ball in one.
have p := @ho_scaled_norm_ge_value R T (JM i.+1) (ZN i.+1) (J r (v r) i.+1) (K (r/16)) r (1/2) x Kx.
have w0 : 0 < r^+i by rewrite exprn_gt0.
have weight0 : (0 <= (r^+i)%:E)%E by rewrite lee_fin; exact: ltW w0.
have term := lee_wpmul2l weight0 p.
have z := le_trans term (le_trans one (sizes s anchor)).
rewrite -EFinM lee_fin in z.
have estimate : ZN i.+1 (J r (v r) i.+1 x) <= M/r^+i.
  rewrite ler_pdivlMr // mulrC; exact: z.
have rw : r1/4 <= r.
  apply: le_trans lo _.
  by rewrite /r -{1}(mul1r s) ler_pM2r ?ler1n.
have recip : r^-1 <= L.
  have rp : r^-1 <= (r1/4)^-1 by rewrite (@lef_pV2 R r (r1/4) r0 f0).
  apply: le_trans rp _.
  by rewrite /L invfM invrK mulrC lerDr ler01.
have recip_power : r^-1 ^+ i <= L^+q.
  have ri0 : 0 <= r^-1 by rewrite invr_ge0; exact: ltW r0.
  apply: le_trans (@lerXn2r R i _ _ ri0 (le_trans ler01 L1) recip) _.
  by apply: ler_weXn2l; [exact L1 | exact: leq_trans (leqnSn i) jq].
apply: le_trans estimate _.
apply: le_trans (_ : M/r^+i <= M*L^+q) _.
- rewrite -exprVn; exact: (@ler_wpM2l R M M0 _ _ recip_power).
by rewrite /M' lerDr; exact: mulr_ge0 H0 (ltW r10).
Qed.

End DecayJetAnchorBound.
