(** Allard (1972), 2.5(1), p. 423. The first differential of
    the inverse chart, for the class-two case used in MK2 3.2. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness
  RealNormUP NormDifferentialUP NormOperatorNormUP HomOperatorNorm HomSpaceTopology EuclideanHomOperator
  NormRegularity NormRegularityDerivativeField NormRegularityLinearMaps
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearOne ContinuousMultilinearNorm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [finite_euclidean_raw_differential]: Allard 2.5(1),
    p. 423, differentiating the chart differential in the construction
    of the second fundamental form. Supporting finite-class version of
    the smooth Euclidean differential field, by Federer 3.1.11, p. 220. *)
Lemma finite_euclidean_raw_differential (R : realType) (m n k : nat)
    (U : set (R_n R m)) (f : R_n R m -> R_n R n) :
  norm_class (inner_norm_real_norm (@euclidean_inner_productP R m))
    (inner_norm_real_norm (@euclidean_inner_productP R n)) U f k.+1 ->
  exists D : R_n R m -> Hom (R_n R m) (R_n R n),
    norm_class (inner_norm_real_norm (@euclidean_inner_productP R m))
      (@euclidean_operator_norm_is_norm R m n) U D k /\
    forall a,U a -> has_norm_differential
      (inner_norm (@euclidean_inner_productP R m)) (inner_norm (@euclidean_inner_productP R n))
      U f a (D a).
Proof.
move=> hf.
pose X := R_n R m.
pose Y := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R m).
pose NY := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R m).
pose hNY := inner_norm_real_norm (@euclidean_inner_productP R n).
pose ON := @euclidean_operator_norm R m n.
pose hON := @euclidean_operator_norm_is_norm R m n.
pose Z := @ContinuousMultilinear.space R 1%N X Y NX NY hNX hNY.
pose ev := @ContinuousMultilinear.evaluation R 1%N X Y NX NY hNX hNY.
pose ZN := @ContinuousMultilinear.norm R 1%N X Y NX NY hNX hNY.
pose hZ := @ContinuousMultilinear.laws R 1%N X Y NX NY hNX hNY.
pose hZN := continuous_multilinear_norm_is_norm hNY hZ.
pose F := @continuous_multilinear_one_evaluation R X Y Z NX NY ev ZN hZ.
have [G [hG hDG]] := @norm_class_derivative_field R X Y NX NY hNX hNY U f k hf.
have hF : norm_bounded_linear ZN ON F.
  exists 1; split; first exact: ler01.
  move=> z; rewrite mul1r; apply: hom_operator_norm_least.
  - exact: (norm_operator_nonnegative (continuous_multilinear_one_norm_laws hZ z)).
  move=> v; exact: (norm_operator_bound (continuous_multilinear_one_norm_laws hZ z) v).
exists (fun x=>F (G x)); split; last exact hDG.
exact (@norm_class_postcompose_linear R X Z (Hom X Y) NX ZN ON hNX hZN hON U G F k hF hG).
Qed.
