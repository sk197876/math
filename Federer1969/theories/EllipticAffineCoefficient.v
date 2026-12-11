(** Federer (1969), 5.2.3, p. 536: a fixed inner-product
    form plus the product of a scalar coefficient and a fixed
    polarization is continuous and bounded in the form norm. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal lra ring.
From Federer Require Import RealNormUP NormClassOneUP NormMetric
  SymmetricForms SymmetricOperatorNorm SymmetricOperatorNormUP
  EllipticCoefficientContinuity EllipticSystemForms.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AffineCoefficient.
Variable R : realType.
Variables X V : lmodType R.
Variable NX : X -> R.
Variable N : V -> R.
Hypothesis hN : is_real_norm N.
Variable U : set X.
Variables F G : S_m V R^o 2.
Variable phi : X -> R^o.
Local Notation A := (fun x => (F+phi x*:G)%R).
Local Notation NR := (fun z : R^o => (`|z|)%R).

(** Source for [elliptic_affine_coefficient_continuous]:
    the coefficient built from the continuous minor on
    p. 536 of Federer 5.2.3 has exactly the continuity
    and boundedness assumed at the beginning of the discussion. *)
Theorem elliptic_affine_coefficient_continuous (M C L : R) :
  0 <= C ->
  (symmetric_operator_norm hN.1 NR F <= M%:E)%E ->
  (symmetric_operator_norm hN.1 NR G <= C%:E)%E ->
  (forall x, U x -> `|phi x| <= L) ->
  norm_class_zero NX NR U phi ->
  (forall x, U x -> (symmetric_operator_norm hN.1 NR (A x) <= (M+L*C)%:E)%E) /\
  is_elliptic_coefficient_continuous NX hN U A.
Proof.
move=> hC hF hG hPhi hCont.
have hF0 := (@symmetric_operator_norm_bound R V R^o N hN.1 NR 2 F M).1 hF.
have hG0 := (@symmetric_operator_norm_bound R V R^o N hN.1 NR 2 G C).1 hG.
split.
- move=> x hx; apply/(symmetric_operator_norm_bound _ _ _)=> t ht.
  rewrite sform_addE sform_scaleE.
  change (is_true (`|F t + phi x * G t| <= M+L*C)).
  apply: le_trans (ler_normD _ _) _.
  rewrite normrM; apply: lerD (hF0 t ht) _.
  exact: ler_pM (normr_ge0 _) (normr_ge0 _) (hPhi x hx) (hG0 t ht).
move=> x hx eps heps.
have hPos : 0<C+1 by lra.
have hR : 0<eps/(C+1) by rewrite divr_gt0.
have [δ [hδ hδphi]] := (hCont x hx).2 _ hR.
exists δ; split=> // y hy hDist.
have hy0 : U (x+(y-x)) by rewrite subrKC.
have hD := hδphi (y-x) hy0 hDist.
rewrite subrKC in hD.
have hFinite : (symmetric_operator_norm hN.1 NR (A y - A x)%R <=
    ((C+1)*`|phi y-phi x|)%:E)%E.
  apply/(symmetric_operator_norm_bound _ _ _)=> t ht.
  rewrite -[(- A x)%R]scaleN1r !sform_addE !sform_scaleE scaleN1r.
  change (is_true (`|F t+phi y*G t-(F t+phi x*G t)| <= (C+1)*`|phi y-phi x|)).
  have hIdentity : F t+phi y*G t-(F t+phi x*G t) = (phi y-phi x)*G t by ring.
  rewrite hIdentity normrM.
  have hGC : `|G t| <= C+1.
    apply: le_trans (hG0 t ht) _.
    by rewrite lerDl.
  have hProd := ler_wpM2l (normr_ge0 (phi y-phi x)) hGC.
  rewrite (mulrC (`|phi y-phi x|) (C+1)) in hProd.
  exact hProd.
apply: le_lt_trans hFinite _.
rewrite lte_fin.
have hScaled : (C+1)*`|phi y-phi x| < (C+1)*(eps/(C+1)).
  by rewrite (ltr_pM2l hPos).
have hTop : (C+1)*(eps/(C+1))=eps.
  by rewrite mulrC divfK // (gt_eqF hPos).
by rewrite hTop in hScaled.
Qed.
End AffineCoefficient.
