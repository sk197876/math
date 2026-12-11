(** Giusti (2003), section 10.3, Theorem 10.13, p. 366.
    Following the argument of Theorems 8.5 and 8.6, use the
    Morrey estimate to bound the coefficient error in (10.45)
    by the Campanato power. Then apply Lemma 7.3 to the
    increasing centred square moment. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealPower RealPowerSuccessor RealPowerExponentOrder.
From Giusti2003 Require Import BoundaryCampanatoFrozenIteration.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section BoundaryHessianCampanatoIteration.
Variable R : realType.

(** Source for [giusti_10_13_morrey_exponent]: under the strict
    Campanato exponent bound of Theorem 10.13, the earlier
    Morrey exponent can be chosen below dimension and with the
    required spare exponent from the coefficient oscillation. *)
Lemma giusti_10_13_morrey_exponent (m alpha lambda : R) :
  0 < m -> lambda < m+2*alpha ->
  exists beta, 0 < beta /\ beta < m /\ lambda < beta+2*alpha.
Proof.
move=> hm hL.
pose p := Order.max 0 (lambda-2*alpha).
have p0 : 0 <= p by rewrite /p le_max lexx.
have hp : p < m.
  by rewrite /p gt_max hm /=; lra.
exists ((p+m)/2); split; first by lra.
split; first by lra.
have hp0 : lambda-2*alpha <= p by rewrite /p le_max lexx orbT.
lra.
Qed.

(** Source for [giusti_10_13_campanato_from_frozen_oscillation]:
    the local radius iteration for (10.54). The Hölder coefficient
    contributes its squared modulus multiplied by the uncentred
    Morrey moment. The bound is uniform in the solution and in
    the right-hand side. *)
Theorem giusti_10_13_campanato_from_frozen_oscillation
    (C L alpha beta lambda d outer : R) :
  0 <= C -> 0 <= L -> 0 < lambda -> lambda < d ->
  lambda <= beta+2*alpha -> 0 < outer -> outer <= 1 ->
  exists r0 K : R, 0 < r0 /\ r0 <= outer /\
  forall (phi energy omega : R -> R) B G,
    0 <= B -> 0 <= G ->
    (forall r, 0 < r -> 0 <= phi r) ->
    (forall r t, 0 < t -> t <= r -> phi t <= phi r) ->
    (forall r, 0 < r -> r < outer ->
      0 <= energy r <= B*real_power r beta) ->
    (forall r, 0 < r -> r < outer ->
      0 <= omega r <= L*real_power r alpha) ->
    (forall r t, 0 < t -> t <= r -> r < outer ->
      phi t <= C*(real_power (t/r) d*phi r+omega r^+2*energy r+G*real_power r lambda)) ->
    forall r t, 0 < t -> t < r -> r < r0 ->
      phi t <= K*(real_power (t/r) lambda*phi r+
        (C*(L^+2*B+G))*real_power t lambda).
Proof.
move=> hC hL hLam hLd hBeta hOuter hOne.
have hMod ep (he : 0 < ep) : exists s : R, 0 < s /\
    forall r, 0 < r -> r < s -> (0:R)^+2 <= ep.
  by exists outer; split=> // r _ _; rewrite expr0n // ltW.
have [r0 [K [hr0 [hr0Out hIter]]]] :=
  @giusti_10_11_decay_from_frozen_comparison R (fun _ => 0) C d lambda outer
    hC hLam hLd hOuter hMod.
exists r0,K; split; first exact hr0.
split; first exact hr0Out.
move=> phi energy omega B G hB hG hP hMon hEnergy hOmega hStep.
pose A := C*(L^+2*B+G).
have hA : 0 <= A := mulr_ge0 hC (addr_ge0 (mulr_ge0 (sqr_ge0 L) hB) hG).
apply: (hIter phi A hA hP hMon)=> r t ht htr hrO.
have hr := lt_le_trans ht htr.
have hr1 := lt_le_trans hrO hOne.
have [hEN hEU] := andP (hEnergy r hr hrO).
have [hON hOU] := andP (hOmega r hr hrO).
have hL0 := mulr_ge0 hL (real_power_nonnegative r alpha).
have hW : omega r^+2 <= (L*real_power r alpha)^+2 by rewrite (ler_sqr hON hL0).
have h0 := ler_pM (sqr_ge0 (omega r)) hEN hW hEU.
have hPow : real_power r (beta+2*alpha) <= real_power r lambda.
  exact: (@real_power_exponent_order_below_one R r lambda (beta+2*alpha) (ltW hr) (ltW hr1) hLam hBeta).
have e0 : (L*real_power r alpha)^+2*(B*real_power r beta) =
    (L^+2*B)*real_power r (beta+2*alpha).
  have eA : real_power r (2*alpha) = (real_power r alpha)^+2.
    rewrite (_ : 2*alpha=alpha+alpha); last by ring.
    by rewrite real_power_add_exponents_positive // expr2.
  rewrite (@real_power_add_exponents_positive R r beta (2*alpha) hr) eA exprMn; ring.
rewrite e0 in h0.
have hB0 := le_trans h0 (@ler_wpM2l R (L^+2*B) (mulr_ge0 (sqr_ge0 L) hB) _ _ hPow).
have h := hStep r t ht htr hrO.
apply: le_trans h _.
rewrite expr0n // addr0.
have e1 : C*real_power (t/r) d*phi r+A*real_power r lambda =
    C*(real_power (t/r) d*phi r+(L^+2*B)*real_power r lambda+G*real_power r lambda).
  by rewrite /A; ring.
rewrite e1.
exact: (@ler_wpM2l R C hC _ _ (lerD (lerD (lexx _) hB0) (lexx _))).
Qed.
End BoundaryHessianCampanatoIteration.
