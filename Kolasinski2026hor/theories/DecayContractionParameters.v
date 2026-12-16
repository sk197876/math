(** Kolasiński, Theorem 9.25. Choose the height parameter first and
    then reduce the tilt tolerance, as in the proof. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ring.
From Federer Require Import RealPower RealPowerNaturalHausdorff.
From MK2 Require Import DecaySupremum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section DecayContractionParameters.
Variables (R : realType) (m : nat).
Variables (C CHT cpsi kappa lambda0 epsilon0 : R).
Local Notation power := ((m%:R:R)^-1).
Local Notation half := (-(1/2:R)).
Local Notation multiplier := ((6:R)^+m+1).

Theorem mk2_9_25_contraction_parameters :
  (0 < m)%N -> 0 < C -> 0 < CHT -> 0 < cpsi -> 0 < kappa < 1 -> 0 < lambda0 -> 0 < epsilon0 ->
  exists lambda epsilon,
    0 < lambda <= lambda0 /\ 0 < epsilon <= epsilon0 /\ multiplier*epsilon <= lambda /\
    C*CHT*real_power lambda power <= kappa/2 /\
    C*CHT*real_power lambda half*cpsi*epsilon <= kappa/2.
Proof.
move=> dim C0 H0 psi0 /andP[k0 _] lambda00 eps00.
have m0 : (0:R) < m%:R by rewrite ltr0n.
have A0 : 0 < C*CHT := mulr_gt0 C0 H0.
have khalf0 : 0 < kappa/2 by rewrite divr_gt0 ?ltr0n.
pose a := (kappa/2)/(C*CHT).
have a0 : 0 < a by rewrite /a divr_gt0.
pose lambda := Num.min lambda0 (a^+m).
have lambda_pos : 0 < lambda by rewrite /lambda lt_min lambda00 exprn_gt0.
have lambda_cap : lambda <= lambda0 by rewrite /lambda ge_min lexx.
have lambda_a : lambda <= a^+m by rewrite /lambda ge_min lexx orbT.
have lambda_power := @real_power_monotone R lambda (a^+m) power (ltW lambda_pos) lambda_a
  (ltac:(by rewrite invr_gt0)).
have a_pow : real_power (a^+m) power=a.
  by rewrite -(@real_power_natural_exponent R a m (ltW a0)) (@real_power_root_cancel R a _ (ltW a0) m0).
rewrite a_pow in lambda_power.
have lambda_term := ler_wpM2l (ltW A0) lambda_power.
have cancel_A : C*CHT*a=kappa/2 by rewrite /a mulrCA mulfV ?gt_eqF // mulr1.
rewrite cancel_A in lambda_term.
pose B := C*CHT*real_power lambda half*cpsi.
have B0 : 0 < B by rewrite /B !mulr_gt0 ?A0 ?psi0 ?real_power_strictly_positive.
have coeff0 : 0 < multiplier by rewrite addr_gt0 ?exprn_gt0 ?ltr0n ?ltr01.
pose epsilon := Num.min epsilon0 (Num.min (lambda/multiplier) ((kappa/2)/B)).
have eps_pos : 0 < epsilon by rewrite /epsilon !lt_min eps00 !divr_gt0 ?lambda_pos ?coeff0 ?khalf0 ?B0.
have eps_cap : epsilon <= epsilon0 by rewrite /epsilon ge_min lexx.
have imposed : epsilon <= lambda/multiplier by rewrite /epsilon !ge_min lexx orbT.
have second : epsilon <= (kappa/2)/B by rewrite /epsilon !ge_min lexx !orbT.
exists lambda,epsilon; split; first by rewrite lambda_pos lambda_cap.
split; first by rewrite eps_pos eps_cap.
split.
- by move: imposed; rewrite ler_pdivlMr // mulrC.
split; first exact lambda_term.
by move: second; rewrite ler_pdivlMr // mulrC.
Qed.

Theorem mk2_9_25_pointwise_height_contraction (lambda epsilon beta phi xi : R) :
  0 <= C -> 0 < CHT -> 0 <= xi <= cpsi*epsilon ->
  C*CHT*real_power lambda power <= kappa/2 ->
  C*CHT*real_power lambda half*cpsi*epsilon <= kappa/2 ->
  beta <= phi -> phi <= C*(real_power lambda power+real_power lambda half*xi)*xi ->
  beta <= CHT^-1*kappa*xi.
Proof.
move=> C0 H0 /andP[xi0 xi_max] first second beta_phi height.
have A : 0 <= C*CHT*real_power lambda half :=
  mulr_ge0 (mulr_ge0 C0 (ltW H0)) (real_power_nonnegative _ _).
have second_bound := ler_wpM2l A xi_max.
rewrite mulrA in second_bound.
have sum := lerD first (le_trans second_bound second).
have split_sum : C*CHT*(real_power lambda power+real_power lambda half*xi) =
    C*CHT*real_power lambda power+C*CHT*real_power lambda half*xi by ring.
have halves : kappa/2+kappa/2=kappa.
  have pair : kappa/2+kappa/2=(kappa/2)*2 by ring.
  by rewrite pair divfK ?pnatr_eq0.
rewrite -split_sum halves in sum.
apply: le_trans beta_phi (le_trans height _).
rewrite -(ler_pM2l H0).
have left : CHT*(C*(real_power lambda power+real_power lambda half*xi)*xi) =
    C*CHT*(real_power lambda power+real_power lambda half*xi)*xi by ring.
have right : CHT*(CHT^-1*kappa*xi) = kappa*xi.
  have regroup : CHT*(CHT^-1*kappa*xi) = (CHT*CHT^-1)*(kappa*xi) by ring.
  by rewrite regroup mulfV ?gt_eqF // mul1r.
rewrite left right.
exact (@ler_wpM2r R xi xi0 _ _ sum).
Qed.

Theorem mk2_9_25_decay_supremum_of_height (beta phi xi : R -> R) (r0 B lambda epsilon : R) :
  0 < r0 -> 0 <= C -> 0 < CHT -> 0 < kappa ->
  C*CHT*real_power lambda power <= kappa/2 ->
  C*CHT*real_power lambda half*cpsi*epsilon <= kappa/2 ->
  (forall s, 0 < s -> (2:R)^+8*s < r0 -> beta s <= B /\ 0 <= xi s <= cpsi*epsilon /\
    xi s <= CHT*mk2_9_25_decay_supremum beta s) ->
  (forall s, 0 < s -> (2:R)^+18*s < r0 -> beta s <= phi s /\
    phi s <= C*(real_power lambda power+real_power lambda half*xi ((2:R)^+10*s))*xi ((2:R)^+10*s)) ->
  exists r, 0 < r <= 1 /\
    (exists b, forall s, 0 < s < r -> mk2_9_25_decay_supremum beta s <= b) /\
    forall s, 0 < (2:R)^+20*s < r ->
      mk2_9_25_decay_supremum beta s <= kappa*mk2_9_25_decay_supremum beta ((2:R)^+20*s).
Proof.
move=> r00 C0 H0 k0 first second upper height.
have step s : 0 < s -> (2:R)^+18*s < r0 -> beta s <= CHT^-1*kappa*xi ((2:R)^+10*s).
  move=> s0 bound.
  have t0 : 0 < (2:R)^+10*s by rewrite mulr_gt0 ?exprn_gt0 ?ltr0n.
  have near : (2:R)^+8*((2:R)^+10*s) < r0 by rewrite mulrA -exprD.
  have [point height_bound] := height s s0 bound.
  exact: (mk2_9_25_pointwise_height_contraction C0 H0 (upper _ t0 near).2.1 first second point height_bound).
exact: (@mk2_9_25_decay_supremum_bound R beta xi r0 B CHT kappa
  r00 H0 k0 (fun s pos near => (upper s pos near).1) (fun s pos near => (upper s pos near).2.2) step).
Qed.

End DecayContractionParameters.
