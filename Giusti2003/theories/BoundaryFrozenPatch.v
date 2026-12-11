(** Giusti (2003), Proposition 10.1, pp. 350–351, and (10.8).
    Choose the patch size so the shifted coefficient on the
    tested patch stays within half the ellipticity constant
    of the form frozen at its centre. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import RealNormUP SymmetricForms SymmetricOperatorNorm
  EllipticSystemForms EllipticCoefficientContinuity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryFrozenPatch.
Variables (R : realType) (X H : lmodType R).
Variables (NX : X -> R) (NH : H -> R).
Hypotheses (hX : is_real_norm NX) (hH : is_real_norm NH).
Local Notation op := (symmetric_operator_norm hH.1 (fun z : R^o => (`|z|)%R)).
Variable A : X -> S_m H R^o 2.
Variable p : X.
Variables (r L c : R).
Hypotheses (hr : 0 < r) (hL : 0 <= L) (hc : 0 < c).
Local Notation K := [set x | NX (x-p) <= r].
Hypothesis hA : forall x y, K x -> K y -> (op (A y-A x)%R <= (L*NX (y-x))%:E)%E.

Theorem giusti_10_1_frozen_shifted_patch :
  exists d : R, 0 < d /\
  forall (e : X) (t : R), NX e <= 1 -> `|t| < d ->
  let U := [set x | NX (x-p) < d] in
  (forall x, U x -> K (x+t*:e)) /\
  (forall x, U x -> (op (A p-A (x+t*:e))%R <= (c/2)%:E)%E) /\
  is_elliptic_coefficient_continuous NX hH U (fun x => A (x+t*:e)).
Proof.
have hL1 : 0 < L+1.
  apply: lt_le_trans (@ltr01 R) _.
  by move: (lerD hL (lexx (1:R))); rewrite add0r.
pose d := Order.min (r/2) (c/(4*(L+1))).
have h4 : 0 < 4*(L+1) by rewrite mulr_gt0 ?ltr0n.
have hd : 0 < d by rewrite /d lt_min !divr_gt0 ?ltr0n.
have hR : d <= r/2 by rewrite /d ge_min lexx.
have hD : d <= c/(4*(L+1)) by rewrite /d ge_min lexx orbT.
exists d; split=> // e t he ht U.
have hStep : NX (t*:e) <= `|t|.
  rewrite (real_seminorm_scale hX.1).
  by move: (@ler_wpM2l R _ (normr_ge0 t) _ _ he); rewrite mulr1.
have hNorm x (hx : U x) : NX ((x+t*:e)-p) < 2*d.
  rewrite addrAC.
  apply: le_lt_trans (real_seminorm_triangle hX.1 (x-p) (t*:e)) _.
  have eD : 2*d = d+d by ring.
  rewrite eD.
  exact: ltrD hx (le_lt_trans hStep ht).
have hp : K p by rewrite /= subrr (real_seminorm_zero hX.1) ltW.
have hIn x (hx : U x) : K (x+t*:e).
  apply: le_trans (ltW (hNorm x hx)) _.
  move: (ler_wpM2l (@ler0n R 2) hR).
  by rewrite mulrCA mulfV ?pnatr_eq0 // mulr1.
split; first exact: hIn.
split.
- move=> x hx.
  apply: le_trans (@hA (x+t*:e) p (hIn x hx) hp) _.
  rewrite lee_fin -opprB (real_seminorm_negate hX.1).
  have hN := ltW (hNorm x hx).
  apply: le_trans (@ler_wpM2l R L hL _ _ hN) _.
  have hB := @ler_wpM2l R (4*(L+1)) (ltW h4) _ _ hD.
  have eB : 4*(L+1)*(c/(4*(L+1))) = c by rewrite mulrC divfK ?gt_eqF.
  rewrite eB in hB.
  have hK : 2*L <= (4*(L+1))/2.
    have eK : (4*(L+1))/2 = 2*L+2 by field; rewrite ?pnatr_eq0 //; apply/eqP; rewrite pnatr_eq0.
    by rewrite eK lerDl ler0n.
  have eL : ((4*(L+1))/2)*d = (4*(L+1)*d)/2 by ring.
  have eML : L*(2*d) = (2*L)*d by ring.
  rewrite eML.
  apply: le_trans (@ler_wpM2r R d (ltW hd) _ _ hK) _.
  rewrite eL.
  exact: (@ler_wpM2r R (2:R)^-1 ltac:(by rewrite invr_ge0 ler0n) _ _ hB).
move=> x hx eps heps.
exists (eps/(L+1)); split; first by rewrite divr_gt0.
move=> y hy hNear.
apply: le_lt_trans (@hA (x+t*:e) (y+t*:e) (hIn x hx) (hIn y hy)) _.
have eTrans : y+t*:e-(x+t*:e) = y-x by rewrite opprD addrACA addrN addr0.
rewrite lte_fin eTrans.
have hPos := real_seminorm_nonnegative hX.1 (y-x).
have hLLe : L <= L+1 by move: (lerD (lexx L) (@ler01 R)); rewrite addr0.
have hB := @ler_wpM2r R _ hPos L (L+1) hLLe.
have hD0 : L+1 != 0 := lt0r_neq0 hL1.
have eD : (L+1)*(eps/(L+1)) = eps by rewrite mulrC divfK.
have hB' : (L+1)*NX (y-x) < eps.
  by rewrite -eD ltr_pM2l.
exact: le_lt_trans hB hB'.
Qed.
End BoundaryFrozenPatch.
