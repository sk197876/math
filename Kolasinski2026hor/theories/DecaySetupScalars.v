(** MK2, 9.2, eq:ds:constants.
    The numerical constants of the decay setup and the bounds
    on the tolerance used in Lemmas 9.12 and 9.13. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals lra ring.
From Federer Require Import RealPower EuclideanBallVolume.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section DecaySetupScalars.
Variables (R : realType) (n k Q : nat).
Local Notation omega := (euclidean_unit_ball_volume R k).
Local Notation root_k := (Num.sqrt (k%:R:R)).
Local Notation eighth := ((2:R)^+8)^-1.
Local Notation delta := ((2:R)^+4)^-1.

Definition mk2_9_2_pinning_constant :=
  32*real_power (16:R) (k%:R/2)*(1+6*root_k)+6.

Definition mk2_9_2_cutoff_product_constant (c_chi : R) :=
  c_chi*(3+mk2_9_2_pinning_constant).

Definition mk2_9_2_slope_tolerance (c_chi kappa eta : R) :=
  Num.min eighth (Num.min (root_k^-1*kappa)
    (Num.min eta (Num.min ((Q%:R)^-1) (delta/(mk2_9_2_cutoff_product_constant c_chi))))).

Definition mk2_9_2_bad_set_tolerance (eps_L eps_G eps_lip eps_Menne : R) :=
  Num.min eighth (Num.min (eighth*omega)
    (Num.min eps_L (Num.min eps_G (Num.min eps_lip eps_Menne)))).

Definition mk2_9_2_comparison_derivative_constant (Gamma0 Gamma2 Gamma8 : R) :=
  real_power 2 (3*k%:R/2)*(Gamma0+Gamma2)*Gamma8.

Definition mk2_9_2_bad_set_measure_constant (GammaM Besicovitch : R) :=
  4*GammaM*k%:R*Besicovitch.

Definition mk2_9_2_small_scale_tilt_constant :=
  Num.max (Num.sqrt (2*k%:R/omega)) (real_power 2 (k%:R/2)).

Definition mk2_9_2_height_tilt_constant :=
  real_power 2 (1+k%:R/2)*(Num.sqrt (2:R)*(4+n%:R)+1).

Definition mk2_9_2_height_constant (Delta1 : R) :=
  1+(2:R)^+k*Num.sqrt (2*Q%:R*omega)*Delta1.

Definition mk2_9_2_maximum_error (gamma Lambda Delta1 Delta2 Delta3 : R) :=
  Num.min (gamma^+2/Delta2) (Num.min (Lambda/Delta1)
    (Num.min (gamma/(Num.sqrt (8*k%:R)*Delta1))
      (Num.min (((4:R)^+k.+1*Delta3)^-1*gamma) (delta*gamma)))).

Definition mk2_9_2_height_mass_tolerance (eps_height : R) :=
  Num.min (omega/2) (eps_height*omega).

Lemma mk2_9_2_pinning_constant_positive : 0 < mk2_9_2_pinning_constant.
Proof.
have power_ge := real_power_nonnegative (16:R) (k%:R/2).
have root_ge := sqrtr_ge0 (k%:R:R).
rewrite /mk2_9_2_pinning_constant.
nra.
Qed.

Lemma mk2_9_2_slope_tolerance_bounds (c_chi kappa eta : R) :
  (0 < k)%N -> (0 < Q)%N -> 0 < c_chi -> 0 < kappa -> 0 < eta ->
  let cstar := mk2_9_2_cutoff_product_constant c_chi in
  let Lambda := mk2_9_2_slope_tolerance c_chi kappa eta in
  [ /\ 0 < Lambda, Lambda <= eighth, Lambda <= root_k^-1*kappa,
    Lambda <= eta & Lambda <= (Q%:R)^-1 /\ cstar*Lambda <= delta ].
Proof.
move=> k0 Q0 chi0 kappa0 eta0 cstar Lambda.
have cp0 := mk2_9_2_pinning_constant_positive.
have star0 : 0 < cstar by rewrite /cstar /mk2_9_2_cutoff_product_constant; apply: mulr_gt0 chi0 _; lra.
have root0 : 0 < root_k by rewrite sqrtr_gt0 ltr0n.
have root_inv0 : 0 < root_k^-1 by rewrite invr_gt0 root0.
have stat0 := mulr_gt0 root_inv0 kappa0.
have Qinv0 : 0 < (Q%:R:R)^-1 by rewrite invr_gt0 ltr0n.
have two0 : 0 < (2:R) by rewrite ltr0n.
have delta0 : 0 < delta by rewrite invr_gt0 (exprn_gt0 4 two0).
have small0 : 0 < delta/cstar by rewrite divr_gt0.
have eighth0 : 0 < eighth by rewrite invr_gt0 (exprn_gt0 8 two0).
split.
- by rewrite /Lambda /mk2_9_2_slope_tolerance !lt_min eighth0 stat0 eta0 Qinv0 small0.
- by rewrite /Lambda /mk2_9_2_slope_tolerance ge_min lexx.
- by rewrite /Lambda /mk2_9_2_slope_tolerance !ge_min lexx !orTb !orbT.
- by rewrite /Lambda /mk2_9_2_slope_tolerance !ge_min lexx !orTb !orbT.
- split.
  + by rewrite /Lambda /mk2_9_2_slope_tolerance !ge_min lexx !orTb !orbT.
  + rewrite mulrC -ler_pdivlMr //.
    by rewrite /Lambda /mk2_9_2_slope_tolerance !ge_min lexx !orbT.
Qed.

Lemma mk2_9_2_maximum_error_bounds gamma Lambda Delta1 Delta2 Delta3 eps :
  (0 < k)%N -> 0 < Delta1 -> 0 < Delta2 ->
  eps <= mk2_9_2_maximum_error gamma Lambda Delta1 Delta2 Delta3 ->
  [ /\ Delta2*eps <= gamma^+2, Delta1*eps <= Lambda,
    Delta1*eps <= gamma/(Num.sqrt (8*k%:R)) &
    eps <= delta*gamma ].
Proof.
move=> k0 D10 D20.
rewrite /mk2_9_2_maximum_error !le_min=> /andP [eterm /andP [lterm /andP [slope /andP [_ small]]]].
have k_positive : 0 < (k%:R:R) by rewrite ltr0n.
have eight0 : 0 < (8:R) by rewrite ltr0n.
have positive_arg := mulr_gt0 eight0 k_positive.
have positive_root : 0 < Num.sqrt (8*k%:R:R) by rewrite sqrtr_gt0.
split=> //.
- by move: eterm; rewrite ler_pdivlMr // mulrC.
- by move: lterm; rewrite ler_pdivlMr // mulrC.
- rewrite (mulrC Delta1 eps) ler_pdivlMr //.
  have equal : eps*Delta1*Num.sqrt (8*k%:R) = eps*(Num.sqrt (8*k%:R)*Delta1) by ring.
  by rewrite equal; move: slope; rewrite ler_pdivlMr ?mulr_gt0.
Qed.

End DecaySetupScalars.
