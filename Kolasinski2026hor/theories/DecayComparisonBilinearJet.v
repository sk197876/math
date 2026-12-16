(** MK2, proof of Lemma 9.13. Read the differential of each
    first-derivative slot from the genuine second derivative.
    The multilinear operator norm bounds the resulting
    bilinear evaluation in both arguments. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Hom RealNormUP NormDifferentialUP NormDifferentialLocal
  ProductInnerDifferential MultilinearSuccessorArguments
  MultilinearArguments ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearOne
  ContinuousMultilinearNorm ContinuousMultilinearEvaluationBound NormHigherDifferentialUP
  NormHigherDifferentialUnique NormHigherDifferentialFirst.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonBilinearJet.
Variables (R : realType) (X Y : lmodType R) (NX : X -> R) (NY : Y -> R).
Variables (hX : is_real_norm NX) (hY : is_real_norm NY).
Local Notation Z j := (@ContinuousMultilinear.space R j X Y NX NY hX hY).
Local Notation ev j := (@ContinuousMultilinear.evaluation R j X Y NX NY hX hY).
Local Notation ZN j := (@ContinuousMultilinear.norm R j X Y NX NY hX hY).
Local Notation laws j := (@ContinuousMultilinear.laws R j X Y NX NY hX hY).
Variables (A : set X) (f : X -> Y) (F : X -> Z 1%N) (G : X -> Z 2%N).
Local Notation HD := (has_norm_higher_differential NX (fun j => ev j) (fun j => ZN j) A f).
Local Notation first := (fun x => continuous_multilinear_one_operator (laws 1%N) (F x)).
Local Notation argument a := [ffun _ : 'I_1 => a].

Theorem mk2_9_13_comparison_jet_slots :
  (forall x, A x -> HD 1%N x (F x)) ->
  (forall x, A x -> HD 2%N x (G x)) ->
  exists D2 : X -> X -> Hom X Y,
    (forall x, A x -> has_norm_differential NX NY A f x (first x)) /\
    (forall x a, A x -> has_norm_differential NX NY A (fun y => first y a) x (D2 x a)) /\
    (forall x a, NY (first x a) <= ZN 1%N (F x)*NX a) /\
    forall x a b, A x -> NY (D2 x a b) <= ZN 2%N (G x)*(NX a*NX b).
Proof.
move=> derivative second.
have approximation_domain : [set x | exists z, HD 1%N x z] = A.
  apply/seteqP; split=> x.
  - move=> [z [F' [_ [L [D0 _]]]]].
    have [w hw] := norm_domain_interior_member hX (norm_differential_interior D0).
    exact: hw.1.
  - by move=> Ax; exists (F x); exact: derivative.
have lift_exists x : exists L : Hom X (Z 1%N), A x ->
    has_norm_differential NX (ZN 1%N) A F x L /\
    forall u v, ev 1%N u (L v) = ev 2%N (multilinear_successor_arguments u v) (G x).
  case: (pselect (A x))=> Ax; last by exists 0; move=> /Ax.
  have [F' [agrees [L [D F_L]]]] := second x Ax.
  exists L=> _; split; last exact: F_L.
  have D_A : has_norm_differential NX (ZN 1%N) A F' x L by rewrite -approximation_domain.
  exact: (@norm_differential_domain_agreement R X (Z 1%N) NX (ZN 1%N) hX A F' F x L
    (fun y Ay => agrees y (F y) (derivative y Ay)) D_A).
have [L data] := choice lift_exists.
exists (fun x a => hom_comp (ev 1%N (argument a)) (L x)).
split.
- move=> x Ax.
  exact: (@norm_higher_differential_first R X Y NX NY hX hY (fun j => Z j)
    (fun j => ev j) (fun j => ZN j) (fun j => laws j) A f x (F x)).1 (derivative x Ax).
split.
- move=> x a Ax.
  have bounded := @continuous_multilinear_evaluation_bounded R 1%N X Y (Z 1%N) NX NY hX
    (ev 1%N) (ZN 1%N) (laws 1%N) (argument a).
  exact: (@norm_differential_postcompose_linear R X (Z 1%N) Y NX (ZN 1%N) NY hX
    (continuous_multilinear_norm_is_norm hY (laws 1%N)) hY A F x (L x)
    (ev 1%N (argument a)) bounded (data x Ax).1).
split.
- move=> x a.
  have bound := multilinear_operator_bound (continuous_multilinear_norm_laws (laws 1%N) (F x)) (argument a).
  by rewrite big_ord1 ffunE in bound.
- move=> x a b Ax.
  rewrite hom_compE (data x Ax).2.
  have bound := multilinear_operator_bound (continuous_multilinear_norm_laws (laws 2%N) (G x))
    (multilinear_successor_arguments (argument a) b).
  rewrite /multilinear_successor_arguments in bound.
  by rewrite multilinear_arguments_cast_product multilinear_arguments_product !big_ord1 !ffunE in bound.
Qed.

End DecayComparisonBilinearJet.
