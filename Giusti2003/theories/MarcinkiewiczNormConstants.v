(** Giusti (2003), Theorems 2.12 and 2.13, (2.41) and (2.47).
    Taking the pth root of the moment estimates gives the printed
    interpolation exponents, with the quasilinear constant explicit. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals ring.
From Federer Require Import RealPower RealPowerDivision RealPowerContinuity RealPowerSuccessor.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section NormConstants.
Variable R : realType.

Lemma giusti_marcinkiewicz_root_bound (p c B b : R) :
  0 < p -> 0 <= c -> 0 <= B -> 0 <= b -> c <= B*b ->
  real_power c p^-1 <= real_power B p^-1 * real_power b p^-1.
Proof.
move=> hp hc hB hb h.
rewrite -real_power_product //.
have hP : 0 < p^-1 by rewrite invr_gt0.
exact: (@real_power_monotone R c (B*b) p^-1 hc h hP).
Qed.

Lemma giusti_2_12_norm_constant (s p Q As Ainf : R) :
  1 < s -> s < p -> 0 < Q -> 0 <= As -> 0 < Ainf ->
  real_power (p*real_power (2*Q*As) s*
    ((p-s)^-1 / real_power (2*Q*Ainf)^-1 (p-s))) p^-1 =
  real_power (p/(p-s)) p^-1 * (2*Q) *
    real_power As (s/p) * real_power Ainf ((p-s)/p).
Proof.
move=> hs hsp hQ hAs hAinf.
have hs0 := lt_trans ltr01 hs.
have hp := lt_trans hs0 hsp.
have hDiff : 0 < p-s by rewrite subr_gt0.
have hQ2 : 0 < 2*Q by rewrite mulr_gt0 ?ltr0n.
have hQAs : 0 <= 2*Q*As := mulr_ge0 (ltW hQ2) hAs.
have hQAi : 0 < 2*Q*Ainf := mulr_gt0 hQ2 hAinf.
have hPi : 0 < p^-1 by rewrite invr_gt0.
have hC : 0 <= p/(p-s) by rewrite divr_ge0 ?ltW.
have e : p*real_power (2*Q*As) s *
    ((p-s)^-1 / real_power (2*Q*Ainf)^-1 (p-s)) =
  (p/(p-s)) * (real_power (2*Q*As) s * real_power (2*Q*Ainf) (p-s)).
  rewrite (@real_power_inverse_base R _ (p-s) hQAi) invrK.
  ring.
have hLeft : real_power (real_power (2*Q*As) s) p^-1 =
    real_power (2*Q) (s/p) * real_power As (s/p).
  rewrite (@real_power_positive_iterate R _ s p^-1 hQAs hs0 hPi).
  exact: (@real_power_product R (2*Q) As _ (ltW hQ2) hAs).
have hRight : real_power (real_power (2*Q*Ainf) (p-s)) p^-1 =
    real_power (2*Q) ((p-s)/p) * real_power Ainf ((p-s)/p).
  rewrite (@real_power_positive_iterate R _ (p-s) p^-1 (ltW hQAi) hDiff hPi).
  exact: (@real_power_product R (2*Q) Ainf _ (ltW hQ2) (ltW hAinf)).
have hSideS := real_power_nonnegative (2*Q*As) s.
have hSideInf := real_power_nonnegative (2*Q*Ainf) (p-s).
rewrite e (@real_power_product R (p/(p-s)) _ p^-1 hC (mulr_ge0 hSideS hSideInf))
  (@real_power_product R _ _ p^-1 hSideS hSideInf) hLeft hRight.
have hS : s/p+(p-s)/p = 1.
  rewrite -mulrDl (_ : s+(p-s) = p); last by ring.
  by rewrite divff ?gt_eqF.
have hBases : real_power (2*Q) (s/p)*real_power (2*Q) ((p-s)/p) = 2*Q.
  by rewrite -real_power_add_exponents_positive // hS real_power_one_exponent ?ltW.
rewrite -{3}hBases.
ring.
Qed.

Definition giusti_2_13_left_exponent (s p r : R) := s*((r-p)/(r-s))/p.
Definition giusti_2_13_right_exponent (s p r : R) := r*((p-s)/(r-s))/p.

Lemma giusti_2_13_norm_exponents (s p r : R) :
  1 < s -> s < p -> p < r ->
  let theta := giusti_2_13_left_exponent s p r in
  let eta := giusti_2_13_right_exponent s p r in
  0 < theta /\ 0 < eta /\ theta+eta = 1 /\ theta/s + eta/r = p^-1.
Proof.
move=> hs hsp hpr theta eta.
have hs0 := lt_trans ltr01 hs.
have hp := lt_trans hs0 hsp.
have hr := lt_trans hp hpr.
have hDiff : 0 < r-s by rewrite subr_gt0; exact: lt_trans hsp hpr.
have hD : 0 < (r-p)/(r-s) by rewrite divr_gt0 // subr_gt0.
have hE : 0 < (p-s)/(r-s) by rewrite divr_gt0 // subr_gt0.
have hT : 0 < theta := divr_gt0 (mulr_gt0 hs0 hD) hp.
have hH : 0 < eta := divr_gt0 (mulr_gt0 hr hE) hp.
split=> //; split=> //.
have e : s*((r-p)/(r-s)) + r*((p-s)/(r-s)) = p.
  apply: (mulIf (lt0r_neq0 hDiff)).
  rewrite mulrDl -[s*_*(r-s)]mulrA -[r*_*(r-s)]mulrA !divfK ?gt_eqF //.
  ring.
split.
- rewrite /theta /eta /giusti_2_13_left_exponent /giusti_2_13_right_exponent
    -mulrDl e.
  by rewrite divff ?gt_eqF.
rewrite /theta /eta /giusti_2_13_left_exponent /giusti_2_13_right_exponent.
have eT : s*((r-p)/(r-s))/p/s = (r-p)/(r-s)/p.
  by rewrite [s*((r-p)/(r-s))]mulrC -!mulrA [s*(p^-1*s^-1)]mulrCA mulfV ?mulr1 ?gt_eqF.
have eH : r*((p-s)/(r-s))/p/r = (p-s)/(r-s)/p.
  by rewrite [r*((p-s)/(r-s))]mulrC -!mulrA [r*(p^-1*r^-1)]mulrCA mulfV ?mulr1 ?gt_eqF.
rewrite eT eH -mulrDl -[(r-p)/(r-s)+(p-s)/(r-s)]mulrDl.
rewrite (_ : r-p+(p-s) = r-s); last by ring.
by rewrite divff ?gt_eqF // mul1r.
Qed.

Lemma giusti_2_13_norm_constant (s p r Q As Ar : R) :
  1 < s -> s < p -> p < r -> 0 < Q -> 0 <= As -> 0 <= Ar ->
  let B := p*((p-s)^-1 + (r-p)^-1) in
  let theta := giusti_2_13_left_exponent s p r in
  let eta := giusti_2_13_right_exponent s p r in
  real_power (B*(real_power (real_power (2*Q*As) s) ((r-p)/(r-s)) *
                 real_power (real_power (2*Q*Ar) r) ((p-s)/(r-s)))) p^-1 =
    real_power B p^-1 * (2*Q) * real_power As theta * real_power Ar eta.
Proof.
move=> hs hsp hpr hQ hAs hAr B theta eta.
have [hT [hH [hSum _]]] := @giusti_2_13_norm_exponents s p r hs hsp hpr.
have hs0 := lt_trans ltr01 hs.
have hp := lt_trans hs0 hsp.
have hr := lt_trans hp hpr.
have hPi : 0 < p^-1 by rewrite invr_gt0.
have hQ2 : 0 < 2*Q by rewrite mulr_gt0 ?ltr0n.
have hQAs : 0 <= 2*Q*As := mulr_ge0 (ltW hQ2) hAs.
have hQAr : 0 <= 2*Q*Ar := mulr_ge0 (ltW hQ2) hAr.
have hDiff : 0 < r-s by rewrite subr_gt0; exact: lt_trans hsp hpr.
have hD : 0 < (r-p)/(r-s) by rewrite divr_gt0 // subr_gt0.
have hE : 0 < (p-s)/(r-s) by rewrite divr_gt0 // subr_gt0.
have hB : 0 <= B by rewrite /B mulr_ge0 ?addr_ge0 ?invr_ge0 ?subr_ge0 ?ltW.
pose Ks := real_power (2*Q*As) s.
pose Kr := real_power (2*Q*Ar) r.
pose d := (r-p)/(r-s).
pose e := (p-s)/(r-s).
have hSideS := real_power_nonnegative Ks d.
have hSideR := real_power_nonnegative Kr e.
have hLeft : real_power (real_power Ks d) p^-1 =
    real_power (2*Q) theta * real_power As theta.
  rewrite (@real_power_positive_iterate R Ks d p^-1 (real_power_nonnegative _ _) hD hPi)
    (@real_power_positive_iterate R (2*Q*As) s _ hQAs hs0 (mulr_gt0 hD hPi)).
  rewrite mulrA.
  exact: (@real_power_product R (2*Q) As theta (ltW hQ2) hAs).
have hRight : real_power (real_power Kr e) p^-1 =
    real_power (2*Q) eta * real_power Ar eta.
  rewrite (@real_power_positive_iterate R Kr e p^-1 (real_power_nonnegative _ _) hE hPi)
    (@real_power_positive_iterate R (2*Q*Ar) r _ hQAr hr (mulr_gt0 hE hPi)).
  rewrite mulrA.
  exact: (@real_power_product R (2*Q) Ar eta (ltW hQ2) hAr).
change (real_power (B*(real_power Ks d*real_power Kr e)) p^-1 =
  real_power B p^-1 * (2*Q) * real_power As theta * real_power Ar eta).
rewrite (@real_power_product R B _ p^-1 hB (mulr_ge0 hSideS hSideR))
  (@real_power_product R _ _ p^-1 hSideS hSideR) hLeft hRight.
have hBases : real_power (2*Q) theta * real_power (2*Q) eta = 2*Q.
  by rewrite -real_power_add_exponents_positive // hSum real_power_one_exponent ?ltW.
rewrite -{3}hBases.
ring.
Qed.
End NormConstants.
