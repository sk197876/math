(** MK2, Lemma 7.6. Convert the Schauder estimate on the
    quarter ball to the original radius weights on the sixteenth ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric CoveringFamilyUP MetricClosedBalls
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearNorm
  NormRegularity NormRegularityOperations NormHigherDifferentialUnique NormHigherDifferentialLocal
  RegularityStatement RegularityJetPartials HoQualitative HoStatement HoQ2Setup HoStepEstimate
  HolderConstant HolderConstantCalculus RealPower RealPowerExponentOrder.
From MK2 Require Import HomogeneousIntegrand HomogeneousEstimate.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SchauderFinalEstimate.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation B := (@metric_closed_ball R T).
Local Notation Bo := (@metric_open_ball R T).
Local Notation Z j := (@ContinuousMultilinear.space R j X Y NX NY GX GY).
Local Notation ev j := (@ContinuousMultilinear.evaluation R j X Y NX NY GX GY).
Local Notation ZN j := (@ContinuousMultilinear.norm R j X Y NX NY GX GY).
Local Notation hZ j := (@ContinuousMultilinear.laws R j X Y NX NY GX GY).
Local Notation ZM j := (ho_jet_metric R m k j).
Local Notation jet := (@regularity_jet R m Y _ hY).
Local Notation Hnorm V f j W t :=
  (@ho_scaled_norm R T (ZM j) (ZN j) (regularity_jet hY V f j : T -> ZM j) W t (1/2)).

Definition mk2_7_6_sixteenth_ball_sum (f : X -> Y) (a : T) (r : R) (q : nat) :=
  (\sum_(1 <= j < q.+1) (r^+j.-1)%:E * Hnorm (Bo a r) f j (B a (r/16)) r)%E.

Theorem mk2_7_6_schauder_final_radius (f : X -> Y) (a : T) (r : R) (q n : nat) :
  0 < r -> (n <= q)%N -> norm_class_all_orders GX GY (Bo a r) f ->
  (mk2_7_6_sixteenth_ball_sum f a r n <=
    ((4:R)^+n)%:E * mk2_6_31_original_ball_sum f a (r/4) q)%E.
Proof.
move=> hr hn hf.
pose rho := r/4.
pose U := Bo a r.
pose V := Bo a rho.
pose W := B a (r/16).
have hrho : 0 < rho by rewrite /rho divr_gt0 ?ltr0n.
have hrr : rho < r by rewrite /rho ltr_pdivrMr ?ltr0n //; lra.
have eW : rho/4=r/16 by rewrite /rho; field; by rewrite ?pnatr_eq0.
have hWV : W `<=` V.
  move=> x hx; have hx0 : mdist a x <= r/16 := hx.
  apply: le_lt_trans hx0 _; rewrite -eW ltr_pdivrMr ?ltr0n //; lra.
have hVU : V `<=` U by move=> x hx; exact: lt_trans hx hrr.
have hClass j : norm_class GX GY V f j := norm_class_open_restriction hVU (ho_open_ball_interior (b := a) (r := rho)) (hf j).
have hJets j x : W x -> regularity_jet hY U f j x=regularity_jet hY V f j x.
  move=> hx.
  have hv := hWV x hx.
  have h0 := regularity_jet_actual (hf j) (hVU x hv).
  have h1 := regularity_jet_actual (hClass j) hv.
  have hR := (@norm_higher_differential_open_restriction R X Y NX NY GX GY
    (fun p => Z p) (fun p => ev p) (fun p => ZN p) (fun p => hZ p) j U V f hVU
    (ho_open_ball_interior (b := a) (r := rho)) x hv _).1 h0.
  exact: (norm_higher_differential_unique GX GY (fun p => hZ p) hR h1).
have hJetNorm j t : Hnorm U f j W t = Hnorm V f j W t.
  have hH : @holder_constant R T (ZM j) W (regularity_jet hY U f j) (1/2)=
    @holder_constant R T (ZM j) W (regularity_jet hY V f j) (1/2).
    apply/eqP; rewrite eq_le; apply/andP; split;
      apply: holder_constant_compare=> c [hc hBound]; split=> // x y hx hy.
    - by rewrite !hJets //; exact: hBound.
    - by rewrite -!hJets //; exact: hBound.
  rewrite /ho_scaled_norm hH; congr (_+_)%E; congr ereal_sup.
  apply: funext=> z; apply: propext.
  by split=> [[x hx <-]|[x hx <-]]; exists x=> //; rewrite hJets.
have hA : W a by rewrite /W /metric_closed_ball /= mdistxx divr_ge0 ?ltW ?ler0n.
have hJ j v : 0 <= ZN j v := real_seminorm_nonnegative (continuous_multilinear_norm_is_norm GY (hZ j)).1 v.
have hPositive j t : (0 <= Hnorm V f j W t)%E.
  rewrite /ho_scaled_norm; apply: adde_ge0.
  - apply: le_trans (_ : (ZN j (regularity_jet hY V f j a))%:E <= _)%E.
    + by rewrite lee_fin; exact: hJ.
    by apply: ereal_sup_ubound; exists a.
  apply: mule_ge0; first by rewrite lee_fin; exact: real_power_nonnegative.
  exact: holder_constant_nonnegative.
have eR : r=4*rho by rewrite /rho mulrC divfK ?pnatr_eq0.
have hP : real_power r (1/2) <= 4*real_power rho (1/2).
  have h4 : (1:R) <= 4 by rewrite ler1n.
  have hHalf : (1/2:R) <= 1 by rewrite ler_pdivrMr ?ltr0n ?mul1r ?ler1n.
  have hb : real_power (4:R) (1/2) <= 4.
    by move: (real_power_exponent_order_above_one h4 hHalf); rewrite real_power_one_exponent ?ler0n.
  have er : real_power r (1/2) = real_power (4:R) (1/2)*real_power rho (1/2).
    rewrite {1}eR (@real_power_product R 4 rho (1/2)) ?ler0n ?ltW //.
  rewrite er.
  exact (ler_wpM2r (real_power_nonnegative _ _) hb).
have hW j : (Hnorm V f j W r <= (4:R)%:E * Hnorm V f j W rho)%E.
  exact (@ho_scaled_norm_weight R T (ZM j) (ZN j) (regularity_jet hY V f j) W rho r (1/2) 4 a
    (hJ j) hA (ler1n R 4) hP).
pose term j := ((rho^+j.-1)%:E * Hnorm V f j W rho)%E.
have hTerm j : (0 <= term j)%E.
  apply: mule_ge0; last exact: hPositive.
  by rewrite lee_fin exprn_ge0 ?ltW.
have hBelow : (\sum_(1 <= j < n.+1) term j <= \sum_(1 <= j < q.+1) term j)%E.
  have hEnd : (n.+1 <= q.+1)%N := hn.
  have hStart : (1 <= n.+1)%N by [].
  rewrite [in X in (_ <= X)%E](big_cat_nat hStart hEnd).
  by rewrite leeDl // sume_ge0.
rewrite /mk2_7_6_sixteenth_ball_sum /mk2_6_31_original_ball_sum -/U -/V -/rho eW -/W.
have h4n : (0 <= ((4:R)^+n)%:E)%E by rewrite lee_fin exprn_ge0 ?ler0n.
have hScaled := lee_wpmul2l h4n hBelow.
apply: le_trans _ hScaled.
rewrite ge0_sume_distrr; last by move=> j _; exact: hTerm.
rewrite !big_seq; apply: lee_sum=> j.
rewrite mem_index_iota=> /andP[h1 hj].
rewrite hJetNorm.
have hpw : (0 <= (r^+j.-1)%:E)%E by rewrite lee_fin exprn_ge0 ?ltW.
apply: le_trans (lee_wpmul2l hpw (hW j)) _.
have eF : r^+j.-1*4=(4:R)^+j*rho^+j.-1.
  have e4 : (4:R)^+j=(4:R)^+j.-1*4 by rewrite -exprSr prednK.
  by rewrite {1}eR exprMn mulrAC e4.
rewrite muleA -EFinM eF EFinM -muleA /term.
apply: lee_wpmul2r; first exact: hTerm.
by rewrite lee_fin ler_weXn2l ?ler1n.
Qed.
End SchauderFinalEstimate.
