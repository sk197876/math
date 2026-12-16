(** MK2, Remark 5.2. The actual first derivative of a class-two
    graph is differentiable as a field with the operator norm. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP EuclideanHomOperator NormDifferentialUP
  NormDifferentialDirectional NormRegularity NormRegularityOperations
  FiniteCoordinates HomSpaceTopology InnerConvex InnerNormInequalities
  NormDifferentialConvexBound NormDifferentialLipschitzBound.
From MK2 Require Import ReachDerivativeFields.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Lemma mk2_5_2_actual_second_field (R : realType) (m n : nat)
    (V : set (R_n R m)) (f : R_n R m -> R_n R n)
    (D : R_n R m -> Hom (R_n R m) (R_n R n)) :
  let hB := @euclidean_inner_productP R m in
  let hP := @euclidean_inner_productP R n in
  let NY := inner_norm hB in let N := inner_norm hP in
  let hNY := inner_norm_real_norm hB in let hN := inner_norm_real_norm hP in
  let OJ := @euclidean_operator_norm R m n in
  norm_class hNY hN V f 2%N ->
  (forall z, V z -> has_norm_differential NY N V f z (D z)) ->
  exists K : _ -> Hom (R_n R m) (Hom (R_n R m) (R_n R n)),
    forall z, V z -> has_norm_differential NY OJ V D z (K z).
Proof.
move=> hB hP NY N hNY hN OJ hClass hD.
have [E [hEC hE]] := @mk2_graph_operator_derivative_field R m n V f 1%N hClass.
have hEq z (hz : V z) : E z = D z := norm_differential_unique hNY hN (hE z hz) (hD z hz).
have hDC := norm_class_domain_agreement hEq hEC.
have [K [hK _]] := @mk2_class_directional_fields R (R_n R m) (Hom (R_n R m) (R_n R n))
  NY OJ hNY (@euclidean_operator_norm_is_norm R m n) V D 0%N hDC.
by exists K.
Qed.

(** Equal admissible constants give the equality of the global Lipschitz
    seminorm and the supremum of the bilinear Hessian norm. *)
Lemma mk2_5_2_second_field_lipschitz_bound (R : realType) (m n : nat)
    (D : R_n R m -> Hom (R_n R m) (R_n R n))
    (K : R_n R m -> Hom (R_n R m) (Hom (R_n R m) (R_n R n))) (M : R) :
  let hB := @euclidean_inner_productP R m in
  let hP := @euclidean_inner_productP R n in
  let NY := inner_norm hB in let N := inner_norm hP in
  let OJ := @euclidean_operator_norm R m n in
  0<=M -> (forall z, has_norm_differential NY OJ setT D z (K z)) ->
  (forall u v, OJ (D u-D v)<=M*NY (u-v)) <->
  (forall z u v, N (K z u v)<=M*(NY u*NY v)).
Proof.
move=> hB hP NY N OJ hM hK.
pose hNY := inner_norm_real_norm hB.
pose hOJ := @euclidean_operator_norm_is_norm R m n.
split.
- move=> hLip z u v.
  have he := @norm_differential_global_lipschitz_bound R (R_n R m) (Hom (R_n R m) (R_n R n))
    NY OJ hNY hOJ D z (K z) M (hK z) hLip u.
  have hv := @hom_operator_norm_bound R (R_n R m) (R_n R n) _ _ hB hP m _
    (@coordinate_basisP R m) (K z u) v.
  rewrite mulrA; exact: le_trans hv (ler_wpM2r (inner_norm_nonnegative hB v) he).
- move=> hBound u v.
  refine (@norm_differential_convex_bound R (R_n R m) (Hom (R_n R m) (R_n R n))
    NY OJ hNY hOJ setT setT D M _ hM _ u v Logic.I Logic.I).
  + by move=> ? ? ? ? ? ?.
  + move=> z _; exists (K z); split; first exact: hK.
    move=> w; apply: (@hom_operator_norm_least R (R_n R m) (R_n R n) _ _ hB hP m _
      (@coordinate_basisP R m) (K z w) (M*NY w) (mulr_ge0 hM (inner_norm_nonnegative hB w)))=> a.
    by rewrite -mulrA; exact: hBound.
Qed.
