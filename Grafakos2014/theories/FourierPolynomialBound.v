(** Grafakos (2014), Proposition 2.2.11(11), pp. 110–111.
    Bounds on the unweighted transform and the pure coordinate
    multipliers of order 2n give a product of integrable bounds. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct.
From Grafakos2014 Require Import FourierCoordinateEnvelope.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section FourierPolynomialBound.
Variable R : realType.
Local Notation W := (@grafakos_fourier_coordinate_envelope R).

Lemma grafakos_fourier_polynomial_bound n (v : 'I_n -> R) (z C : R) :
  0 <= z -> z <= C ->
  (forall j, ((v j)^+2)^+n*z <= C) ->
  z <= ((2:R)^+2)^+n*C * \prod_(j < n) W (v j).
Proof.
case: n v=> [|n] v hz hC hTail.
  rewrite !expr0 big_ord0 mul1r mulr1; exact: hC.
have hC0 := le_trans hz hC.
have [i _ hi] := @arg_maxP _ _ [the finType of 'I_n.+1] ord0 xpredT (fun j => `|v j|) erefl.
pose a := Order.max 1 `|v i|.
have ha1 : 1 <= a by rewrite le_max lexx.
have ha : 0 < a := lt_le_trans ltr01 ha1.
have hT : (a^+2)^+n.+1*z <= C.
  case: (leP `|v i| 1)=> hi1.
  - have hEq : a = 1 by rewrite /a max_l.
    rewrite hEq !expr1n mul1r; exact: hC.
  have he : `|v i|^+2 = (v i)^+2.
    rewrite -normrX; exact: ger0_norm (sqr_ge0 _).
  have hEq : a = `|v i| by rewrite /a max_r ?ltW.
  rewrite hEq he.
  exact: hTail.
pose d := ((2:R)*a)^-1.
have hd0 : 0 <= d by rewrite /d invr_ge0 mulr_ge0 ?ler0n ?ltW.
have hCoord j : d^+2 <= W (v j).
  apply: le_trans _ (@grafakos_fourier_coordinate_envelope_bound R (v j)).
  have hia : `|v i| <= a by rewrite /a le_max lexx orbT.
  have hj : `|v j| <= a := le_trans (hi j erefl) hia.
  have hp : 0 < 1+`|v j| := ltr_wpDr (normr_ge0 _) ltr01.
  have hpa : 0 < 2*a by rewrite mulr_gt0 ?ltr0n.
  have hUp : 1+`|v j| <= 2*a by lra.
  have hInv : 0 < (1+`|v j|)^-1 by rewrite invr_gt0.
  rewrite (ler_sqr hd0 (ltW hInv)).
  by rewrite /d (@lef_pV2 R _ _ hpa hp).
have hLower : (d^+2)^+n.+1 <= \prod_(j < n.+1) W (v j).
  rewrite -{1}(card_ord n.+1) -prodr_const.
  apply: ler_prod=> j _.
  by rewrite sqr_ge0 hCoord.
have hZa : z <= ((a^+2)^+n.+1)^-1*C.
  have hpos : 0 < (a^+2)^+n.+1 by rewrite !exprn_gt0.
  have hInv : 0 < ((a^+2)^+n.+1)^-1 by rewrite invr_gt0.
  have h := @ler_wpM2l R _ (ltW hInv) _ _ hT.
  by rewrite mulrA mulVf ?gt_eqF // mul1r in h.
have hFactor : ((a^+2)^+n.+1)^-1*C = ((2:R)^+2)^+n.+1*C*(d^+2)^+n.+1.
  rewrite /d -!exprM exprVn.
  pose k := (2*n.+1)%N.
  change ((a^+k)^-1*C = ((2:R)^+k)*C*((2*a)^+k)^-1).
  rewrite exprMn invfM.
  have hTwo : ((2:R)^+k) != 0 by rewrite gt_eqF ?exprn_gt0 ?ltr0n.
  set A := a^+k; set P := (2:R)^+k.
  symmetry; transitivity ((P*P^-1)*(A^-1*C)).
  - ring.
  by rewrite mulfV ?mul1r.
apply: le_trans hZa _.
rewrite hFactor; apply: ler_wpM2l=> //.
by rewrite mulr_ge0 ?exprn_ge0 ?sqr_ge0.
Qed.
End FourierPolynomialBound.
