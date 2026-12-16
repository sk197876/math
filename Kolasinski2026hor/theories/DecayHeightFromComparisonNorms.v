(** Kolasiński, Lemma 9.24. Substitute the unnormalised mass,
    gradient and mean errors from 9.16, 9.17, 9.19, 9.22 and 9.23
    into the normalised height from 9.21. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal ring.
From Federer Require Import RealPower RealPowerSuccessor RealPowerNaturalHausdorff RealPowerContinuity RealPowerHalfNatural
  ExtendedPositivePower.
From MK2 Require Import DecayHeightEstimate DecayHeightNormalisation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayHeightFromComparisonNorms.
Variables (R : realType) (m : nat).
Variables (s lambda xi C1 C2 C3 C4 C5 C6 : R).
Variables (phi : \bar R) (mass : \bar R) (matching tilt gradient energy defect mean_s mean_large : R).
Local Notation mR := (m%:R:R).
Local Notation a := (real_power s (- (mR/2))).
Local Notation b := (real_power s (- (m.+2%:R/2))).
Local Notation lambda_small := (real_power lambda mR^-1).
Local Notation lambda_large := (real_power lambda (- (1/2))).
Local Notation d := (fine mass).

Theorem mk2_9_24_height_from_comparison_norms :
  (0 < m)%N -> 0 < s -> 0 <= lambda -> 0 <= xi ->
  0 <= C1 -> 0 <= C2 -> 0 <= C4 -> 0 <= C5 -> 0 <= C6 ->
  (0 <= mass <= (lambda*s^+m)%:E)%E -> (mass <= (C1*s^+m*xi^+2)%:E)%E ->
  0 <= tilt <= xi -> 0 <= gradient -> 0 <= energy -> 0 <= mean_s -> 0 <= mean_large ->
  (phi <= (C4*b)%:E * (matching%:E + extended_positive_power mass (1/2+mR^-1)))%E ->
  b*matching <= C5*(lambda_small*(a*Num.sqrt d+tilt+a*gradient) +
    lambda_large*(real_power s (-mR-1)*(mean_s+mean_large))) ->
  gradient <= 3*energy -> energy^+2 <= C2*s^+m*xi^+2 -> s^-m*defect <= C3*xi^+2 ->
  s^-m.+1*mean_s <= C6*(s^-m*(defect+energy^+2)) ->
  s^-m.+1*mean_large <= C6*(s^-m*(defect+energy^+2)) ->
  let C := C4*(C5+1)*Num.max (Num.sqrt C1+1+3*Num.sqrt C2) (2*C6*(C3+C2)) in
  (phi <= (C*(lambda_small+lambda_large*xi)*xi)%:E)%E.
Proof.
move=> dim s0 lambda0 xi0 C10 C20 C40 C50 C60 /andP[mass0 mass_bound] holes /andP[tilt0 tilt_bound]
  gradient0 energy0 mean_s0 mean_large0 height interpolate gradient_bound energy_bound defect_bound small large.
have mass_fin : mass \is a fin_num by rewrite (ge0_fin_numE mass0); exact: le_lt_trans mass_bound (ltry _).
have massE : mass=d%:E := esym (fineK mass_fin).
have d0 := fine_ge0 mass0.
rewrite massE lee_fin in mass_bound holes.
have [a0 b0] : 0 <= a /\ 0 <= b by split; exact: real_power_nonnegative.
have scale0 : 0 <= s^-m.+1 by rewrite invr_ge0 exprn_ge0 ?ltW.
have match_height :
    (phi <= (C4*(b*matching + b*real_power d (1/2+mR^-1)))%:E)%E.
  rewrite massE /extended_positive_power -EFinD -EFinM in height.
  have regroup : C4*b*(matching+real_power d (1/2+mR^-1)) =
      C4*(b*matching+b*real_power d (1/2+mR^-1)) by ring.
  by rewrite regroup in height.
have missing := @mk2_9_24_normalised_missing_base R m s lambda d dim s0 lambda0 d0 mass_bound.
have root : real_power d (1/2)=Num.sqrt d.
  case: (eqVneq d 0)=> [->|different].
  - by rewrite real_power_zero_base ?sqrtr0 // divf_neq0 ?oner_eq0 ?pnatr_eq0.
  by apply: real_power_positive_square_root; rewrite lt_def different d0.
rewrite root in missing.
have holes_root := @mk2_9_24_normalised_square_root R m s d C1 xi s0 d0 C10 xi0 holes.
have energy_root := @mk2_9_24_normalised_square_root R m s (energy^+2) C2 xi s0 (sqr_ge0 _) C20 xi0 energy_bound.
rewrite sqrtr_sqr (ger0_norm energy0) in energy_root.
have squared : s^-m*energy^+2=(a*energy)^+2.
  have half : (real_power s (mR/2))^+2=s^+m.
    by rewrite real_power_half_natural // -exprM mulnC exprM sqr_sqrtr ?ltW.
  by rewrite exprMn real_power_negative_exponent // exprVn half.
have scale_one : real_power s (-mR-1)=s^-m.+1.
  have exponent : (-mR-1:R) = - (m.+1%:R) by rewrite -opprD -addn1 natrD.
  by rewrite exponent real_power_negative_exponent // real_power_natural_exponent ?ltW.
rewrite scale_one [s^-m.+1*(_+_)]mulrDr in interpolate.
rewrite mulrDr squared in small large.
have grad_cap : a*gradient <= 3*(a*energy).
  by have lifted := ler_wpM2l a0 gradient_bound; rewrite mulrCA in lifted.
apply: le_trans match_height _; rewrite lee_fin.
exact (@mk2_9_24_height_from_comparison_estimates R m C1 C2 C3 C4 C5 C6 lambda xi
  _ (a*Num.sqrt d) tilt (a*energy) (a*gradient) (s^-m*defect) (s^-m.+1*mean_s) (s^-m.+1*mean_large)
  (b*matching) (b*real_power d (1/2+mR^-1)) C40 C50 C60 xi0 (mulr_ge0 a0 (sqrtr_ge0 _)) tilt0
  (mulr_ge0 a0 gradient0) (mulr_ge0 a0 energy0) (mulr_ge0 scale0 mean_s0) (mulr_ge0 scale0 mean_large0)
  (lexx _) missing interpolate holes_root tilt_bound energy_root grad_cap defect_bound C20 small large).
Qed.

End DecayHeightFromComparisonNorms.
