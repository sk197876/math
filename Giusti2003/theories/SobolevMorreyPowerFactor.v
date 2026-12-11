(** Giusti (2003), Theorem 3.8, p. 93. Divide the two integrated
    gradient bounds by the lower bound for the intersection volume. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals ring.
From Federer Require Import RealPower RealPowerNaturalHausdorff RealPowerContinuity RealPowerSuccessor
  ConjugateExponents LpConjugatePair.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Local Lemma giusti_3_8_integer_base_power (R : realType) (t q : R) m :
  0 < t -> real_power (t^+m) q = real_power t (m%:R*q).
Proof.
move=> ht; elim: m=> [|m IH]; first by rewrite expr0 mul0r real_power_one_base real_power_zero_exponent.
rewrite exprS (@real_power_product R t (t^+m) q (ltW ht) (exprn_ge0 _ (ltW ht))) IH.
have e : (m.+1)%:R*q = q+m%:R*q by rewrite -natr1 mulrDl mul1r addrC.
by rewrite e real_power_add_exponents_positive.
Qed.

Lemma giusti_3_8_morrey_power_factor (R : realType) (m : nat) (p d omega G : R) :
  1 < p -> 0 < d -> 0 < omega ->
  let q := finite_conjugate_exponent p in
  let gamma := 1-m%:R/p in
  (2*(d*(real_power (omega*d^+m) q^-1*G)/gamma))/(omega*(d/2)^+m) =
  (((2:R)^+m.+1*real_power omega (-p^-1))/gamma)*G*real_power d gamma.
Proof.
move=> hp hd ho q gamma.
pose V := omega*d^+m.
have hV : 0 < V by rewrite /V mulr_gt0 ?exprn_gt0.
have eDen : omega*(d/2)^+m = V*((2:R)^+m)^-1.
  by rewrite /V (exprMn m) exprVn mulrA.
have eQ : q^-1-1= -p^-1.
  have h := finite_conjugate_exponent_reciprocals hp.
  by rewrite -h; ring.
have ePart : real_power V q^-1 * V^-1 = real_power V (-p^-1).
  rewrite -eQ [q^-1-1]addrC.
  have eInv : real_power V (-1) = V^-1 by rewrite real_power_negative_exponent ?real_power_one_exponent ?ltW.
  by rewrite -{1}eInv -real_power_add_exponents_positive // addrC.
have eD : d*real_power V (-p^-1) = real_power omega (-p^-1)*real_power d gamma.
  rewrite /V (@real_power_product R omega (d^+m) (-p^-1) (ltW ho) (exprn_ge0 _ (ltW hd))).
  rewrite (@giusti_3_8_integer_base_power R d (-p^-1) m hd) mulrN.
  have eExp : gamma = 1+(-(m%:R * p^-1)) by rewrite /gamma.
  rewrite eExp real_power_add_exponents_positive // real_power_one_exponent ?ltW //.
  ring.
rewrite eDen [ (V * ((2:R)^+m)^-1)^-1 ]invfM [(((2:R)^+m)^-1)^-1]invrK.
rewrite -/V [2^+m.+1]exprS.
transitivity ((2*(2:R)^+m/gamma)*G*(d*(real_power V q^-1*V^-1))); first ring.
by rewrite ePart eD; ring.
Qed.
