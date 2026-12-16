(** Kolasiński, Remark 9.2 and Theorem 9.25. Verify the positivity
    and smallness of the tolerances in the order in which the
    contraction proof chooses them. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ring lra.
From Federer Require Import EuclideanBallVolume RealPower.
From Menne2012 Require Import Lemma57Statement.
From MK2 Require Import DecaySetupScalars.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section DecaySetupTolerances.
Variables (R : realType) (m Q : nat).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Local Notation delta := (((2:R)^+4)^-1).
Local Notation cp := (@mk2_9_2_pinning_constant R m).
Local Notation eighth := (((2:R)^+8)^-1).

Theorem mk2_9_2_cutoff_slope_tolerance (cstar kappa eta : R) :
  (0 < m)%N -> (0 < Q)%N -> cp <= cstar -> 0 < kappa <= 1 -> 0 < eta ->
  exists Lambda, [ /\ 0 < Lambda <= kappa,
    Lambda <= kappa/Num.sqrt (m%:R:R), Lambda <= (Q%:R:R)^-1,
    Lambda <= eta & Lambda <= delta/2 /\ cstar*Lambda <= delta ].
Proof.
move=> m0 Q0 cp_star /andP[k0 k1] eta0.
have cp0 := @mk2_9_2_pinning_constant_positive R m.
have star0 := lt_le_trans cp0 cp_star.
have factor0 : 0 < 3+cp by rewrite addr_gt0 ?ltr0n.
pose cchi := cstar/(3+cp).
have cchi0 : 0 < cchi := divr_gt0 star0 factor0.
have star_eq : @mk2_9_2_cutoff_product_constant R m cchi = cstar.
  by rewrite /mk2_9_2_cutoff_product_constant /cchi divfK ?gt_eqF.
have [positive small by_root by_eta [by_Q by_star]] :=
  @mk2_9_2_slope_tolerance_bounds R m Q cchi kappa eta m0 Q0 cchi0 k0 eta0.
pose Lambda := @mk2_9_2_slope_tolerance R m Q cchi kappa eta.
have root1 : (1:R) <= Num.sqrt (m%:R:R).
  by rewrite -[leLHS]sqrtr1 ler_sqrt ?ler01 ?ler1n.
have root0 := lt_le_trans ltr01 root1.
have inv_le : (Num.sqrt (m%:R:R))^-1 <= 1.
  by rewrite -[leLHS]div1r ler_pdivrMr // mul1r.
have by_kappa : Lambda <= kappa.
  have cap := @ler_wpM2r R kappa (ltW k0) _ _ inv_le.
  by rewrite mul1r in cap; exact: le_trans by_root cap.
have eighth_small : eighth <= delta/2.
  by rewrite -!natrX; lra.
exists Lambda; split=> //.
- by rewrite positive by_kappa.
- by rewrite mulrC.
split; first exact: le_trans small eighth_small.
by rewrite -star_eq.
Qed.

Local Notation Delta1 G0 G2 G8 := (@mk2_9_2_comparison_derivative_constant R m G0 G2 G8).
Local Notation Delta2 Nb := (@mk2_9_2_bad_set_measure_constant R m (menne2012_gamma7 R m Q) Nb%:R).
Local Notation Delta3 := (@mk2_9_2_small_scale_tilt_constant R m).

Theorem mk2_9_2_positive_tilt_and_height_tolerances (Lambda gamma G0 G2 G8 eta8 : R) (Nb : nat) :
  (0 < m)%N -> (0 < Nb)%N -> 0 < Lambda -> 0 < gamma <= 1 ->
  0 < G0 -> 0 < G2 -> 0 < G8 -> 0 < eta8 ->
  let eps0 := @mk2_9_2_maximum_error R m gamma Lambda (Delta1 G0 G2 G8) (Delta2 Nb) Delta3 in
  let lambda0 := @mk2_9_2_height_mass_tolerance R m eta8 in
  [ /\ 0 < eps0, eps0 < 1/2, 0 < lambda0,
    lambda0 <= omega/2 & lambda0 <= eta8*omega ].
Proof.
move=> m0 Nb0 L0 /andP[g0 g1] G00 G20 G80 eta80 eps0 lambda0.
have omega0 := (@euclidean_unit_ball_volumeE R m).2.
have D10 : 0 < Delta1 G0 G2 G8.
  rewrite /mk2_9_2_comparison_derivative_constant.
  exact: mulr_gt0 (mulr_gt0 (real_power_strictly_positive _ (ltr0n R 2)) (addr_gt0 G00 G20)) G80.
have D20 : 0 < Delta2 Nb.
  have gamma70 : 0 < menne2012_gamma7 R m Q.
    have Q0 : (0:R) <= Q%:R by rewrite ler0n.
    have five := exprn_ge0 m (ler0n R 5).
    rewrite /menne2012_gamma7; nra.
  by rewrite /mk2_9_2_bad_set_measure_constant !mulr_gt0 ?ltr0n ?gamma70.
have D30 : 0 < Delta3.
  rewrite /mk2_9_2_small_scale_tilt_constant lt_max; apply/orP; right.
  exact: real_power_strictly_positive _ (ltr0n R 2).
have root0 : 0 < Num.sqrt (8 * m%:R:R) by rewrite sqrtr_gt0 mulr_gt0 ?ltr0n.
have delta0 : 0 < delta by rewrite invr_gt0 exprn_gt0 ?ltr0n.
have power4 : 0 < (4:R)^+m.+1*Delta3 by rewrite mulr_gt0 ?exprn_gt0 ?ltr0n.
split.
- have inv4 : 0 < ((4:R)^+m.+1*Delta3)^-1 by rewrite invr_gt0.
  have t1 := divr_gt0 (exprn_gt0 2 g0) D20.
  have t2 := divr_gt0 L0 D10.
  have t3 := divr_gt0 g0 (mulr_gt0 root0 D10).
  have t4 := mulr_gt0 inv4 g0.
  have t5 := mulr_gt0 delta0 g0.
  by rewrite /eps0 /mk2_9_2_maximum_error !lt_min t1 t2 t3 t4 t5.
- have term : eps0 <= delta*gamma by rewrite /eps0 /mk2_9_2_maximum_error !ge_min lexx !orbT.
  have bound := le_trans term (ler_wpM2l (ltW delta0) g1).
  rewrite mulr1 in bound; apply: le_lt_trans bound _.
  by rewrite -natrX; lra.
- by rewrite /lambda0 /mk2_9_2_height_mass_tolerance lt_min divr_gt0 ?mulr_gt0 ?ltr0n ?omega0.
- by rewrite /lambda0 /mk2_9_2_height_mass_tolerance ge_min lexx.
by rewrite /lambda0 /mk2_9_2_height_mass_tolerance ge_min lexx orbT.
Qed.

End DecaySetupTolerances.
