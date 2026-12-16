(** Kolasiński, Lemma 10.5, equation (jc:vbounds).
    Read an individual weighted jet from the estimate of 7.6
    and restrict it to the common comparison ball. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormRegularity ContinuousMultilinearSealed ContinuousMultilinearNorm
  RegularityStatement RegularityJetPartials CoveringFamilyUP MetricClosedBalls
  HoStatement HoScaledNormLaws HoOrderBound HoJetPartials HolderConstant RealPower.
From MK2 Require Import AreaSchauderFinalEstimate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetSolutionPartials.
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
Local Notation U r := (@metric_open_ball R T (0%R:T) r).
Local Notation K r := (@metric_closed_ball R T (0%R:T) r).
Local Notation jet r v j := (@regularity_jet R m Y _ JP (U r) v j).
Local Notation ZN j := (@ContinuousMultilinear.norm R j X Y NX NY GX GY).
Local Notation laws j := (@ContinuousMultilinear.laws R j X Y NX NY GX GY).
Local Notation JM j := (ho_jet_metric R m l j).
Local Notation scaled f r s j W := (@ho_scaled_norm R T (JM j) (ZN j) (jet r f j) W s (1/2)).

Lemma mk2_10_5_jet_term_of_sixteenth_ball_sum (f : X -> Y) (r : R) (j q : nat) :
  0 < r -> (1 <= j <= q)%N ->
  ((r^+j.-1)%:E*scaled f r r j (K (r/16)) <=
    mk2_7_6_sixteenth_ball_sum f (0%R:T) r q)%E.
Proof.
move=> r0 /andP[j1 jq].
pose term i := ((r^+i.-1)%:E*scaled f r r i (K (r/16)))%E.
have centre : K (r/16) 0 by rewrite /metric_closed_ball /= mdistxx divr_ge0 ?ltW ?ler0n.
have positive i : (0 <= term i)%E.
  apply: mule_ge0; first by rewrite lee_fin exprn_ge0 ?ltW.
  apply: le_trans _ (@ho_scaled_norm_ge_value R T (JM i) (ZN i) (jet r f i) (K (r/16)) r (1/2) 0 centre).
  rewrite lee_fin.
  exact: (real_seminorm_nonnegative (continuous_multilinear_norm_is_norm GY (laws i)).1 _).
change (term j <= \sum_(1 <= i < q.+1) term i)%E.
have jq' : (j.+1 <= q.+1)%N by rewrite ltnS.
rewrite (big_cat_nat (leq_trans j1 (leqnSn j)) jq').
rewrite (big_cat_nat j1 (leqnSn j)) big_nat1.
have before : (0 <= \sum_(1 <= i < j) term i)%E by apply: sume_ge0=> i _; exact: positive.
have after : (0 <= \sum_(j.+1 <= i < q.+1) term i)%E by apply: sume_ge0=> i _; exact: positive.
exact (le_trans (@leeDr R (term j) (\sum_(1 <= i < j) term i) before)
  (@leeDl R ((\sum_(1 <= i < j) term i)+term j)%E (\sum_(j.+1 <= i < q.+1) term i) after)).
Qed.

Lemma mk2_10_5_comparison_partial_bounds (f : X -> Y) (s r M : R) (j q : nat)
    (w : seq 'I_m) :
  0 < s -> 0 <= M -> s <= r -> 2*s <= r/16 ->
  (1 <= j <= q)%N -> size w=j -> norm_class GX GY (U r) f j ->
  (mk2_7_6_sixteenth_ball_sum f (0%R:T) r q <= M%:E)%E ->
  ho_size_bound JP (K (2*s)) s (1/2) (regularity_partial JP (U r) f w)
    (2*M/s^+j.-1).
Proof.
move=> s0 M0 sr s16 j_range wj smooth estimate.
have r0 := lt_le_trans s0 sr.
have outer_in : K (2*s) `<=` K (r/16) by move=> x near; exact: le_trans near s16.
have domain_in : K (2*s) `<=` U r.
  move=> x near; apply: le_lt_trans (outer_in x near) _.
  by rewrite ltr_pdivrMr ?ltr0n // -{1}(mulr1 r) ltr_pM2l ?ltr1n.
have k0 : K (2*s) 0 by rewrite /metric_closed_ball /= mdistxx mulr_ge0 ?ltW ?ler0n.
have positive j' : (0 <= scaled f r s j' (K (2*s)))%E.
  apply: le_trans _ (@ho_scaled_norm_ge_value R T (JM j') (ZN j') (jet r f j') (K (2*s)) s (1/2) 0 k0).
  rewrite lee_fin.
  exact: (real_seminorm_nonnegative (continuous_multilinear_norm_is_norm GY (laws j')).1 _).
have scaled_le := @ho_scaled_norm_le R T (JM j) (ZN j) (jet r f j) (K (2*s)) (K (r/16))
  s r (1/2) outer_in (ltW s0) sr (ltac:(by rewrite divr_gt0 ?ltr0n)).
have pow_le : ((s^+j.-1)%:E <= (r^+j.-1)%:E)%E.
  rewrite lee_fin.
  exact (lerXn2r _ (ltW s0) (ltW r0) sr).
have weighted := @mk2_10_5_jet_term_of_sixteenth_ball_sum f r j q r0 j_range.
have local : ((s^+j.-1)%:E*scaled f r s j (K (2*s)) <= M%:E)%E.
  apply: le_trans _ (le_trans weighted estimate).
  apply: le_trans (lee_wpmul2r (positive j) pow_le) _.
  apply: lee_wpmul2l _ scaled_le.
  by rewrite lee_fin exprn_ge0 ?ltW.
pose a := M/s^+j.-1.
pose h := a/real_power s (1/2).
have pow0 : 0 < s^+j.-1 by rewrite exprn_gt0.
have a0 : 0 <= a := divr_ge0 M0 (ltW pow0).
have p0 : 0 < real_power s (1/2) := real_power_strictly_positive _ s0.
have scale_cap : (scaled f r s j (K (2*s)) <= a%:E)%E.
  by rewrite /a EFinM lee_pdivlMr // muleC.
have [word' word'_E] : exists t : {ffun 'I_j -> 'I_m}, [seq t i | i <- enum 'I_j]=w.
  have size_eq : size w == j by rewrite wj.
  pose tuple_w := @Tuple j 'I_m w size_eq.
  exists [ffun i => tnth tuple_w i].
  rewrite -[RHS](map_tnth_enum tuple_w).
  by apply: eq_map=> i; rewrite ffunE.
exists a,h; do !split=> //.
- move=> x near.
  rewrite -word'_E.
  apply: le_trans (ho_partial_le_jet_norm word' smooth (domain_in x near)) _.
  rewrite -lee_fin.
  exact: (le_trans (@ho_scaled_norm_ge_value R T (JM j) (ZN j) (jet r f j) (K (2*s)) s (1/2) x near) scale_cap).
- exact: divr_ge0 a0 (ltW p0).
- have raw := @ho_scaled_norm_ge_holder R T (JM j) (ZN j) (jet r f j) (K (2*s)) s (1/2) 0
    (fun z => real_seminorm_nonnegative (continuous_multilinear_norm_is_norm GY (laws j)).1 z) k0.
  have hb : (holder_constant (K (2*s)) (jet r f j : T -> JM j) (1/2) <= h%:E)%E.
    rewrite /h EFinM lee_pdivlMr // muleC.
    exact: le_trans raw scale_cap.
  rewrite -word'_E.
  exact: (ho_partial_holder_bound word' smooth domain_in (holder_constant_finite_bound hb)).2.
have pe : real_power s (1/2)*h=a.
  by rewrite /h mulrCA mulfV ?mulr1 ?gt_eqF.
have twice : a + a = 2*M/s^+j.-1 by rewrite /a; ring.
by rewrite pe twice.
Qed.

End DecayJetSolutionPartials.
