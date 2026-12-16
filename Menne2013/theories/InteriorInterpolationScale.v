(** Menne (2013), Lemma 3.6, p. 725. Scale the finite
    interpolation cover before applying Simon's absorption lemma. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealPower RealPowerContinuity
  RealPowerSuccessor RealPowerNaturalHausdorff.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section InteriorInterpolationScale.
Variables (R : realType) (m : nat).
Variable gamma : R.
Local Notation P := (@real_power R).
Local Notation sigma := (m%:R+gamma).
Local Notation kappa := (m%:R+gamma+1).

Lemma menne_3_6_interpolation_packing_scale (r eta c : R) :
  0 < r -> 0 < eta -> 0 <= c -> c*((eta*r)/4)^+m <= r^+m ->
  c <= (4/eta)^+m /\
  c*P (eta*r) sigma <= (4:R)^+m*(P eta gamma*P r sigma).
Proof.
move=> hr heta hc hPack.
have h4 : 0 < (4:R) := ltr0n R 4.
have hd : 0 < eta*r/4 by rewrite divr_gt0 ?mulr_gt0.
have hEtaM : 0 < eta^+m by rewrite exprn_gt0.
have hs : c <= (4/eta)^+m.
  rewrite -(ler_pM2r (exprn_gt0 m hd)); apply: le_trans hPack _.
  rewrite -exprMn.
  have e : (4/eta)*(eta*r/4)=r.
    transitivity (((4:R)*4^-1)*(eta*eta^-1)*r); first ring.
    by rewrite !mulfV ?gt_eqF ?mul1r.
  by rewrite e.
split; first exact hs.
apply: le_trans (ler_wpM2r (real_power_nonnegative _ _) hs) _.
rewrite (@real_power_product R eta r sigma (ltW heta) (ltW hr))
  (@real_power_add_exponents_positive R eta m%:R gamma heta)
  (@real_power_natural_exponent R eta m (ltW heta)) exprMn exprVn.
have e : (4:R)^+m*(eta^+m)^-1*(eta^+m*P eta gamma*P r sigma)
  = (4:R)^+m*((eta^+m)^-1*eta^+m)*(P eta gamma*P r sigma) by ring.
have hn : eta^+m != 0 by rewrite gt_eqF.
by rewrite e (mulVf hn) mulr1.
Qed.

Lemma menne_3_6_interpolation_radius_scaling (r eta c A B H E : R) :
  0 < r -> 0 < eta -> 0 <= c -> 0 <= A -> 0 <= B -> 0 <= H -> 0 <= E ->
  c*((eta*r)/4)^+m <= r^+m ->
  P r kappa * (P r (-sigma) * (c*(A*P (eta*r) sigma*H+B/(eta*r)*E)))
  <= ((4:R)^+m*A*P eta gamma)*(P r kappa*H)+(4/eta)^+m*(B/eta)*E.
Proof.
move=> hr he hc hA hB hH hE hPack.
have [hBnd hSc] := @menne_3_6_interpolation_packing_scale r eta c hr he hc hPack.
have hNorm : P r kappa * P r (-sigma) = r.
  rewrite -real_power_add_exponents_positive //.
  have e : kappa + -sigma = 1 by ring.
  by rewrite e real_power_one_exponent ?ltW.
rewrite mulrA hNorm.
have eSplit : r*(c*(A*P (eta*r) sigma*H+B/(eta*r)*E)) =
    r*(c*(A*P (eta*r) sigma*H))+r*(c*(B/(eta*r)*E)) by ring.
rewrite eSplit.
apply: lerD.
- have e : r*(c*(A*P (eta*r) sigma*H))
      = (r*A*H)*(c*P (eta*r) sigma) by ring.
  rewrite e.
  have h := ler_wpM2l (mulr_ge0 (mulr_ge0 (ltW hr) hA) hH) hSc.
  apply: le_trans h _.
  have ew : P r kappa = P r sigma*r.
    by rewrite real_power_add_exponents_positive // real_power_one_exponent ?ltW.
  rewrite ew.
  have eScale : (r*A*H)*((4:R)^+m*(P eta gamma*P r sigma)) =
      (4:R)^+m*A*P eta gamma*(P r sigma*r*H) by ring.
  by rewrite eScale.
have e : r*(c*(B/(eta*r)*E))=c*(B/eta)*E.
  rewrite invfM.
  have eInv : r*(c*(B*(eta^-1*r^-1)*E))=(r*r^-1)*(c*(B/eta)*E) by ring.
  by rewrite eInv mulfV ?gt_eqF ?mul1r.
rewrite e.
exact (ler_wpM2r hE (ler_wpM2r (divr_ge0 hB (ltW he)) hBnd)).
Qed.
End InteriorInterpolationScale.
