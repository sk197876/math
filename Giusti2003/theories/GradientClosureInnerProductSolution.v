(** Giusti (2003), §10.4, equation (10.61), pp. 369–370.
    For the Laplacian the variational form is the gradient inner
    product itself. Apply the gradient closure solution theorem
    with both form constants equal to one. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals.
From Federer Require Import Hom InnerProductUP InnerProductRestriction InnerRestrictedNorm
  InnerNorm HilbertSpaceUP ModuleQuotient SubspaceCarrier.
From Giusti2003 Require Import HilbertGradientClosure GradientClosureSolution.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section GradientClosureInnerProductSolution.
Variables (R : realType) (V E : lmodType R).
Variable B : V -> V -> R.
Hypothesis hB : is_inner_product B.
Variable D : {linear E -> V}.
Local Notation W := (@giusti_gradient_closure R V E B hB D).
Local Notation G := (subspace_space W).
Local Notation Bc := (@restricted_inner_product R V B W).
Local Notation hW := (@restricted_inner_productP R V B hB W).
Local Notation N := (inner_norm hB).
Local Notation inc := (@subspace_val R V W).

Theorem giusti_10_61_gradient_inner_product_solution (L : Hom E R^o) (C : R) :
  is_hilbert_space hB -> 0 <= C -> (forall e, `|L e| <= C*N (D e)) ->
  exists v : G, (forall e, B (inc v) (D e) = L e) /\ N (inc v) <= C.
Proof.
move=> hV hC hL.
have hSym : is_symmetric_bilinear Bc := conj (inner_bilinear hW) (inner_symmetric hW).
have hBounds z : 1*Bc z z <= Bc z z <= 1*Bc z z by rewrite !mul1r lexx.
have [w [hW' [hN _]]] := @giusti_10_15_solution_on_gradient_closure R V E B hB D
  Bc L 1 1 C hV hSym ltr01 hBounds hC hL.
exists w; split.
- move=> e; have h := hW' e.
  by rewrite /restricted_inner_product (@giusti_gradient_test_liftE R V E B hB D e) in h.
by rewrite -restricted_inner_normE mul1r in hN *.
Qed.
End GradientClosureInnerProductSolution.
