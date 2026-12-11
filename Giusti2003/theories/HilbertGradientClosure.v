(** Giusti (2003), Theorem 10.15, pp. 368–369.
    The completion of the test gradients in the field norm. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology.
From Federer Require Import ModuleQuotient SubspaceCarrier InnerProductUP
  InnerNorm InnerMetric InnerNormedTopology InnerProductRestriction InnerRestrictedNorm
  HilbertSpaceUP HilbertFormCompactness RealNormUP NormMetric
  NormClosureLaws NormedSubspace
  CompleteMetricUP CompleteMetricIsometricBijection ClosedNormSubspaceCompleteness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HilbertGradientClosure.
Variables (R : realType) (V E : lmodType R).
Variable B : V -> V -> R.
Hypothesis hB : is_inner_product B.
Variable D : {linear E -> V}.
Local Notation N := (inner_norm hB).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation T := (inner_metric_space hB).
Local Notation S := (real_norm_metric_space hN).

Local Definition test_gradient_subspace : subspace V.
Proof.
refine (@Subspace R V (fun w => exists e : E, D e = w) _ _ _).
- by exists 0; rewrite linear0.
- move=> x y [e <-] [f <-]; by exists (e+f); rewrite linearD.
- move=> c x [e <-]; by exists (c *: e); rewrite linearZ.
Defined.

Definition giusti_gradient_closure : subspace V.
Proof.
refine (@Subspace R V (fun w => @closure S test_gradient_subspace w) _ _ _).
- apply: subset_closure; exact: subspace_zero.
- move=> x y hx hy.
  apply: (@norm_closure_add_stable R V N hN test_gradient_subspace _ x y hx hy).
  move=> a b ha hb; exact: subspace_add ha hb.
- move=> c x hx.
  apply: (@norm_closure_rational_scale_stable R V N hN test_gradient_subspace _ c x hx).
  move=> q a ha; exact: subspace_scale ha.
Defined.

Lemma giusti_gradient_closure_test (e : E) : giusti_gradient_closure (D e).
Proof. apply: subset_closure; by exists e. Qed.

Local Notation W := giusti_gradient_closure.
Local Notation hW := (@restricted_inner_productP R V B hB W).

Theorem giusti_gradient_closure_hilbert : is_hilbert_space hB -> is_hilbert_space hW.
Proof.
move=> hV.
have hVT : is_complete_metric_space T.
  move=> F hF hCF.
  exact: (proj1 (@cvg_ex [the pnbhsType of T] F) (hV F hF hCF)).
have hVS : is_complete_metric_space S.
  refine (@complete_metric_isometric_bijection R S T
    (fun x : S => (x : T)) (fun x : T => (x : S)) _ _ _ hVT).
  - by move=> x.
  - by move=> y.
  by move=> x y; rewrite inner_metric_distanceE real_norm_metric_distanceE.
have hClosed : closed (fun w : S => W w) by exact: closed_closure.
have hC := @closed_norm_subspace_complete R V N hN W hVS hClosed.
pose U := real_norm_metric_space (subspace_norm_laws hN W).
pose J := inner_metric_space hW.
have hJ : is_complete_metric_space J.
  refine (@complete_metric_isometric_bijection R J U
    (fun x : J => (x : U)) (fun x : U => (x : J)) _ _ _ hC).
  - by move=> x.
  - by move=> y.
  move=> x y; rewrite inner_metric_distanceE real_norm_metric_distanceE restricted_inner_normE.
  by [].
move=> F hF hCF.
have [w hw] := hJ F hF hCF.
exact: (@cvgP [the pnbhsType of J] F w hw).
Qed.
End HilbertGradientClosure.
