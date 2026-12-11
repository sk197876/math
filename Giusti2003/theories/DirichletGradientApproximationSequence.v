(** Giusti (2003), Theorem 10.15, pp. 368–369.
    A gradient in the closed energy space has a sequence of actual
    smooth test gradients converging in the quadratic norm. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom InnerProductUP InnerProductRestriction InnerRestrictedNorm InnerNorm
  ModuleQuotient SubspaceCarrier RealErrorOrderLimit ExtendedRealOrderLimit ReciprocalSequenceLimits.
From Giusti2003 Require Import HilbertGradientClosure GradientClosureSolution.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletGradientApproximationSequence.
Variables (R : realType) (V E : lmodType R).
Variable B : V -> V -> R.
Hypothesis hB : is_inner_product B.
Variable D : {linear E -> V}.
Local Notation W := (@giusti_gradient_closure R V E B hB D).
Local Notation G := (subspace_space W).
Local Notation hW := (@restricted_inner_productP R V B hB W).
Local Notation len := (inner_norm hB).
Local Notation NW := (inner_norm hW).
Local Notation inc := (@subspace_val R V W).
Local Notation t := (@giusti_gradient_test_lift R V E B hB D).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).

Theorem giusti_10_15_dirichlet_gradient_sequence (v : V) : W v ->
  exists phi : nat -> E, Lim (fun j => len (D (phi j)-v)).
Proof.
move=> hv.
pose w := @subspace_lift R V W v hv.
have eW : inc w = v := @subspace_liftE R V W v hv.
have hLocal j : exists e : E, len (D e-v) < (j.+1%:R : R)^-1.
  have he : 0 < (j.+1%:R : R)^-1 by rewrite invr_gt0 ltr0n.
  have [e hNear] := @giusti_gradient_test_dense R V E B hB D w _ he.
  exists e.
  rewrite -eW -(@giusti_gradient_test_liftE R V E B hB D e) -linearB -restricted_inner_normE.
  have heq : t e-w = -(w-t e) by rewrite opprB.
  by rewrite heq inner_normN.
have [f hf] := choice hLocal.
exists f.
apply: reciprocal_natural_error_limit=> j.
by rewrite (ger0_norm (inner_norm_nonnegative hB _)); exact: ltW (hf j).
Qed.
End DirichletGradientApproximationSequence.
