(** Giusti (2003), Proposition 10.1, pp. 350–351, and (10.7)–(10.8).
    Young's inequality absorbs the terms linear in the gradient of
    the cut-off difference quotient. *)
From mathcomp Require Import all_boot all_order all_algebra reals ring lra.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section BoundaryEnergyAbsorption.
Variable R : realType.

Lemma giusti_10_1_cutoff_energy_absorption (alpha M W Z b : R) :
  0 < alpha -> alpha*W^+2 <= M*Z^+2+b*(W+Z) ->
  W^+2 <= ((2*M+1)/alpha)*Z^+2+((alpha+1)/alpha^+2)*b^+2.
Proof.
move=> hAlpha hEnergy.
have hyW : 2*alpha*b*W <= (alpha*W)^+2+b^+2.
  have h := sqr_ge0 (alpha*W-b).
  have e : (alpha*W-b)^+2 = (alpha*W)^+2 + b^+2 - 2*alpha*b*W by ring.
  by rewrite e subr_ge0 in h.
have hyZ : 2*(b*Z) <= b^+2+Z^+2.
  have h := sqr_ge0 (b-Z).
  have e : (b-Z)^+2 = b^+2+Z^+2-2*(b*Z) by ring.
  by rewrite e subr_ge0 in h.
have hSum := lerD hyW (ler_wpM2l (ltW hAlpha) hyZ).
have hScale : 0 <= 2*alpha by rewrite mulr_ge0 ?ler0n ?ltW.
have h := ler_wpM2l hScale hEnergy.
have eW : 2*alpha*(M*Z^+2+b*(W+Z)) =
  2*alpha*M*Z^+2+(2*alpha*b*W + alpha*(2*(b*Z))) by ring.
rewrite eW in h.
have h2 := le_trans h (lerD (lexx (2*alpha*M*Z^+2)) hSum).
have e1 : 2*alpha*(alpha*W^+2) = alpha^+2*W^+2+alpha^+2*W^+2 by ring.
have e2 : 2*alpha*M*Z^+2+((alpha*W)^+2+b^+2+alpha*(b^+2+Z^+2)) =
  alpha^+2*W^+2 + alpha*(2*M+1)*Z^+2+(alpha+1)*b^+2 by ring.
rewrite e1 e2 -addrA lerD2l in h2.
have hAlphaSq : 0 < alpha^+2 by rewrite exprn_gt0.
rewrite -(@ler_pM2l R (alpha^+2) hAlphaSq _ _).
apply: le_trans h2 _.
have hA0 : alpha != 0 by rewrite gt_eqF.
have hAA0 : alpha^+2 != 0 by rewrite gt_eqF.
have ef : alpha^+2*((2*M+1)/alpha*Z^+2+((alpha+1)/alpha^+2)*b^+2) =
    alpha*(2*M+1)*Z^+2+(alpha+1)*b^+2.
  field; by rewrite ?hA0 ?hAA0.
by rewrite ef.
Qed.
End BoundaryEnergyAbsorption.
