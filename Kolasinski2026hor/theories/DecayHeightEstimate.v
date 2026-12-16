(** Kolasiński, Lemma 9.24. Substitute the normalised mass,
    tilt, energy and mean comparison bounds into the height
    estimate. The constant is the maximum used in the proof. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ring.
From Federer Require Import RealPower RealPowerSuccessor RealPowerContinuity RealPowerNaturalHausdorff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Lemma mk2_9_24_normalised_missing_base (R : realType) (m : nat) (s lambda d : R) :
  (0 < m)%N -> 0 < s -> 0 <= lambda -> 0 <= d -> d <= lambda*s^+m ->
  real_power s (- (m.+2%:R/2))*real_power d (1/2+(m%:R)^-1) <=
  real_power lambda (m%:R)^-1*(real_power s (- (m%:R/2))*real_power d (1/2)).
Proof.
move=> dim s0 lambda0 d0 bound.
have m0 : (0:R) < m%:R by rewrite ltr0n.
have inv_m0 : 0 < (m%:R : R)^-1 by rewrite invr_gt0.
have half0 : 0 < (1/2:R) by rewrite divr_gt0 ?ltr0n.
case: (ltP 0 d)=> [positive_d|d_le].
2: have -> : d = 0 by apply/eqP; rewrite eq_le d_le d0.
2: by rewrite !real_power_zero_base ?gt_eqF ?addr_gt0 // !mulr0.
have split_d := @real_power_add_exponents_positive R d (1/2) (m%:R)^-1 positive_d.
have small_pow := @real_power_monotone R d (lambda*s^+m) (m%:R)^-1 d0 bound inv_m0.
have root : real_power (s^+m) (m%:R)^-1 = s.
  by rewrite -real_power_natural_exponent ?ltW // real_power_root_cancel ?ltW.
rewrite (@real_power_product R lambda (s^+m) (m%:R)^-1 lambda0 (exprn_ge0 _ (ltW s0))) root in small_pow.
have inverse_scale : real_power s (- (m.+2%:R/2)) = real_power s (- (m%:R/2))*s^-1.
  have exponent : (- (m.+2%:R/2) : R) = - (m%:R/2) + -1.
    have expand : (m.+2%:R : R) = m%:R+2 by rewrite -addn2 natrD.
    rewrite expand mulrDl mulfV ?pnatr_eq0 //; ring.
  by rewrite exponent real_power_add_exponents_positive // (@real_power_negative_exponent R s 1 s0)
    real_power_one_exponent ?ltW.
rewrite split_d inverse_scale.
have inv_s0 : 0 <= s^-1 by rewrite invr_ge0 ltW.
have cap := @ler_wpM2l R (real_power s (- (m%:R/2))*s^-1)
  (mulr_ge0 (real_power_nonnegative _ _) inv_s0) _ _
  (@ler_wpM2l R (real_power d (1/2)) (real_power_nonnegative _ _) _ _ small_pow).
apply: le_trans cap _.
have scale_cancel : s^-1*s = 1 by rewrite mulVf ?gt_eqF.
have regroup : (real_power s (- (m%:R/2))*s^-1)*
    (real_power d (1/2)*(real_power lambda (m%:R)^-1*s)) =
  (s^-1*s)*(real_power lambda (m%:R)^-1*(real_power s (- (m%:R/2))*real_power d (1/2))) by ring.
by rewrite regroup scale_cancel mul1r.
Qed.

Section DecayHeightEstimate.
Variables (R : realType) (m : nat).
Variables (C1 C2 C3 C4 C5 C6 lambda xi : R).
Variables (phi holes tilt energy gradient defect error_small error_large : R).
Variables (matching missing : R).
Local Notation first := (real_power lambda (m%:R)^-1).
Local Notation second := (real_power lambda (- (1/2))).

Theorem mk2_9_24_height_from_comparison_estimates :
  0 <= C4 -> 0 <= C5 -> 0 <= C6 -> 0 <= xi -> 0 <= holes -> 0 <= tilt ->
  0 <= gradient -> 0 <= energy -> 0 <= error_small -> 0 <= error_large ->
  phi <= C4*(matching+missing) -> missing <= first*holes ->
  matching <= C5*(first*(holes+tilt+gradient)+second*(error_small+error_large)) ->
  holes <= Num.sqrt C1*xi -> tilt <= xi -> energy <= Num.sqrt C2*xi ->
  gradient <= 3*energy -> defect <= C3*xi^+2 -> 0 <= C2 ->
  error_small <= C6*(defect+energy^+2) -> error_large <= C6*(defect+energy^+2) ->
  let C := C4*(C5+1)*Num.max (Num.sqrt C1+1+3*Num.sqrt C2) (2*C6*(C3+C2)) in
  phi <= C*(first+second*xi)*xi.
Proof.
move=> C40 C50 C60 xi0 holes0 tilt0 grad0 en0 err_s0 err_l0 height missing_le interp
  holes_le tilt_le en_le grad_le defect_le C20 err_s err_l.
pose M := Num.max (Num.sqrt C1+1+3*Num.sqrt C2) (2*C6*(C3+C2)).
pose C := C4*(C5+1)*M.
change (is_true (phi <= C*(first+second*xi)*xi)).
have first0 : 0 <= first := real_power_nonnegative _ _.
have second0 : 0 <= second := real_power_nonnegative _ _.
have interpolated := le_trans height (@ler_wpM2l R C4 C40 _ _ (lerD interp missing_le)).
have weighted_holes : first*holes <= first*(holes+tilt+gradient).
  apply: (@ler_wpM2l R first first0).
  have h : holes <= holes+tilt by rewrite lerDl.
  by apply: le_trans h _; rewrite lerDl.
have regroup : C5*(first*(holes+tilt+gradient)+second*(error_small+error_large)) +
    first*(holes+tilt+gradient) <= (C5+1)*(first*(holes+tilt+gradient)+second*(error_small+error_large)).
  rewrite [(C5+1)*_]mulrDl [(1:R)*_]mul1r.
  apply: lerD (lexx _) _; rewrite lerDl.
  exact: mulr_ge0 second0 (addr_ge0 err_s0 err_l0).
have inter := le_trans interpolated (@ler_wpM2l R C4 C40 _ _
  (le_trans (lerD (lexx _) weighted_holes) regroup)).
have en_sq := @lerXn2r R 2 _ _ en0 (mulr_ge0 (sqrtr_ge0 C2) xi0) en_le.
rewrite exprMn sqr_sqrtr // in en_sq.
have grad_bound : gradient <= (3*Num.sqrt C2)*xi.
  rewrite -mulrA; exact: (le_trans grad_le (@ler_wpM2l R 3 (@ler0n R 3) _ _ en_le)).
have first_bound : holes+tilt+gradient <= (Num.sqrt C1+1+3*Num.sqrt C2)*xi.
  have compare := lerD (lerD holes_le tilt_le) grad_bound.
  have identity : Num.sqrt C1*xi+xi+(3*Num.sqrt C2)*xi = (Num.sqrt C1+1+3*Num.sqrt C2)*xi by ring.
  by rewrite identity in compare.
have error_bound : error_small+error_large <= (2*C6*(C3+C2))*xi^+2.
  have compare := @ler_wpM2l R C6 C60 _ _ (lerD defect_le en_sq).
  have sum := lerD (le_trans err_s compare) (le_trans err_l compare).
  have regroup_errors : C6*(C3*xi^+2+C2*xi^+2)+C6*(C3*xi^+2+C2*xi^+2)
    = (2*C6*(C3+C2))*xi^+2 by ring.
  by rewrite regroup_errors in sum.
have M_first : Num.sqrt C1+1+3*Num.sqrt C2 <= M by rewrite /M le_max lexx.
have M_second : 2*C6*(C3+C2) <= M by rewrite /M le_max lexx orbT.
have first_M := le_trans first_bound (@ler_wpM2r R xi xi0 _ M M_first).
have second_M := le_trans error_bound (@ler_wpM2r R (xi^+2) (sqr_ge0 xi) _ M M_second).
have combined := lerD (@ler_wpM2l R first first0 _ _ first_M) (@ler_wpM2l R second second0 _ _ second_M).
have C51 := addr_ge0 C50 ler01.
have bound := le_trans inter (@ler_wpM2l R C4 C40 _ _ (@ler_wpM2l R (C5+1) C51 _ _ combined)).
have identity : C4*((C5+1)*(first*(M*xi)+second*(M*xi^+2))) = C*(first+second*xi)*xi.
  by rewrite /C; ring.
by rewrite identity in bound.
Qed.

End DecayHeightEstimate.
