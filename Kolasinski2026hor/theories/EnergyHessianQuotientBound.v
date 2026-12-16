(** MK2, Lemma 6.16, pp. 21–22.
    The Hessian operator bound controls both the increments of the
    first differential and its approximating directional quotients. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanHomInnerCharts
  InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP
  SymmetricForms SymmetricOperatorNorm
  EllipticSystemForms NormDifferentialUP NormDifferentialConvexBound.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HessianQuotientBound.
Variables (R : realType) (m k : nat).
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm hH).
Local Notation hN := (inner_norm_real_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation B := (S_m H R^o 2).
Local Notation opnorm := (@symmetric_operator_norm R H R^o N hN.1 NS 2).
Variables (dF : H -> Hom H R^o) (Hess : H -> B) (M : R).
Hypotheses (hM0 : 0 <= M) (hM : forall z, (opnorm (Hess z) <= M%:E)%E).
Variable w : H.
Variable L : H -> Hom H R^o.
Hypotheses
  (hD : forall z, has_norm_differential N NS setT (fun q => dF q w) z (L z))
  (hL : forall z v, L z v = elliptic_form_value (Hess z) v w).

Lemma mk2_6_16_first_variation_evaluation_lipschitz s t :
  `|dF s w-dF t w| <= (M*N w)*N (s-t).
Proof.
apply: (@norm_differential_convex_bound R H R^o N NS hN GS setT setT
  (fun z => dF z w) (M*N w) (fun _ _ _ _ _ _ _ => Logic.I)
  (mulr_ge0 hM0 (inner_norm_nonnegative hH w)) _ s t Logic.I Logic.I).
move=> z _; exists (L z); split; first exact: hD.
move=> v; rewrite hL mulrAC; exact: (@elliptic_form_value_bound R H N hN (Hess z) M (hM z) v w).
Qed.

Lemma mk2_6_16_first_variation_quotient_bound e z u :
  0 < e -> `|e^-1*(dF (z+e*:u) w-dF z w)| <= M*N u*N w.
Proof.
move=> he.
have heI : 0 < e^-1 by rewrite invr_gt0.
rewrite normrM (ger0_norm (ltW heI)).
have h := mk2_6_16_first_variation_evaluation_lipschitz (z+e*:u) z.
have eZ : z+e*:u-z=e*:u by rewrite [z+e*:u]addrC addrK.
rewrite eZ (real_seminorm_scale hN.1) (ger0_norm (ltW he)) in h.
apply: le_trans (ler_wpM2l (ltW heI) h) _.
have eProd : e^-1 * ((M*N w)*(e*N u)) = (e^-1*e)*(M*N w*N u) by ring.
by rewrite eProd mulVf ?gt_eqF // mul1r mulrAC.
Qed.

Lemma mk2_6_16_first_variation_quotient_lipschitz e u z z' :
  0 < e ->
  `|e^-1*(dF (z+e*:u) w-dF z w)-e^-1*(dF (z'+e*:u) w-dF z' w)| <=
    (2*e^-1*(M*N w))*N (z-z').
Proof.
move=> he.
have heI : 0 < e^-1 by rewrite invr_gt0.
pose f q := dF q w.
have h := mk2_6_16_first_variation_evaluation_lipschitz (z+e*:u) (z'+e*:u).
have h' := mk2_6_16_first_variation_evaluation_lipschitz z z'.
have eZ : z+e*:u-(z'+e*:u)=z-z' by rewrite opprD addrACA addrN addr0.
rewrite eZ in h.
rewrite -mulrBr normrM (ger0_norm (ltW heI)).
have eF : f (z+e*:u)-f z-(f (z'+e*:u)-f z') =
    (f (z+e*:u)-f (z'+e*:u))+(f z'-f z).
  by ring.
change (e^-1*`|f (z+e*:u)-f z-(f (z'+e*:u)-f z')| <= (2*e^-1*(M*N w))*N (z-z')).
rewrite eF.
apply: le_trans (ler_wpM2l (ltW heI) (ler_normD _ _)) _.
rewrite [`|f z'-f z|]distrC.
apply: le_trans (ler_wpM2l (ltW heI) (lerD h h')) _.
have -> : e^-1*((M*N w)*N (z-z')+(M*N w)*N (z-z')) =
  (2*e^-1*(M*N w))*N (z-z') by ring.
exact: lexx _.
Qed.
End HessianQuotientBound.
