(** Federer (1969), 5.2.3, p. 536: the unperturbed
    coefficient in the example is the Hilbert inner product,
    and the diagonal of the same form is the squared norm. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals constructive_ereal.
From Federer Require Import InnerProductUP InnerNorm InnerNormInequalities HilbertFormCompactness
  RealNormUP SymmetricForms SymmetricOperatorNorm SymmetricOperatorNormUP
  EllipticSystemForms EllipticTwoForm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [elliptic_inner_two_form_exists]: the
    inner-product term in the coefficient of Federer 5.2.3,
    p. 536. The form-norm bound is Cauchy's inequality, 1.7.2. *)
Theorem elliptic_inner_two_form_exists (R : realType) (V : lmodType R)
    (B : V -> V -> R) (hB : is_inner_product B) :
  exists A : S_m V R^o 2,
  (forall x y, elliptic_form_value A x y=B x y) /\
  (symmetric_operator_norm (inner_norm_real_norm hB).1 (fun z : R^o => (`|z|)%R) A <= 1%:E)%E.
Proof.
have hS : is_symmetric_bilinear B by split; [exact: inner_bilinear|exact: inner_symmetric].
have [A hA] := elliptic_two_form_exists hS.
exists A; split; first exact: hA.
apply/(symmetric_operator_norm_bound _ _ _).
move=> /tupleP [x t]; case/tupleP: t=> y t; rewrite (tuple0 t)=> ht.
have hx := ht ord0.
have hy := ht ord_max.
change (is_true (inner_norm hB x<=1)) in hx.
change (is_true (inner_norm hB y<=1)) in hy.
change (is_true (`|elliptic_form_value A x y|<=1)).
rewrite hA; apply: (le_trans (inner_cauchy hB x y)).
have hProd := ler_pM (inner_norm_nonnegative hB x) (inner_norm_nonnegative hB y) hx hy.
by rewrite mul1r in hProd.
Qed.
