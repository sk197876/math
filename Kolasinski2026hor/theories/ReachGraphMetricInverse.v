(** MK2, Corollary 3.17. Invert the induced metric field.
    Its inverse is of class one on the base domain. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormRegularity EuclideanHomOperator
  NormClassHigherOperatorInverseField ContinuousMultilinearSealed ContinuousOperatorUP.
From MK2 Require Import ReachGraphMetric ReachGraphMetricClass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachGraphMetricInverse.
Variables (R : realType) (m q : nat).
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation B := (Hom V V).
Local Notation H := (Hom V W).
Local Notation NV := (inner_norm (@euclidean_inner_productP R m)).
Local Notation GV := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation NB := (@euclidean_operator_norm R m m).
Local Notation GB := (@euclidean_operator_norm_is_norm R m m).
Local Notation GH := (@euclidean_operator_norm_is_norm R m q).
Local Notation G := (@mk2_graph_metric R m q).

Lemma mk2_graph_metric_inverse_class (A : set V) (D : V -> H) k :
  norm_class GV GH A D k ->
  exists I : V -> B,
    norm_class GV GB A I k /\
    forall x, cancel (G (D x)) (I x) /\ cancel (I x) (G (D x)) /\ NB (I x) <= 1.
Proof.
move=> hD.
have [I hI] := choice (fun x : V => mk2_graph_metric_inverse (D x)).
exists I; split; last exact hI.
pose idB := hom_of_linear (linear_id B).
pose M j := @ContinuousMultilinear.space R j V B NV NB GV GB.
pose ev j := @ContinuousMultilinear.evaluation R j V B NV NB GV GB.
pose MN j := @ContinuousMultilinear.norm R j V B NV NB GV GB.
have hM j := @ContinuousMultilinear.laws R j V B NV NB GV GB.
have hInv x : A x ->
    (forall v, idB (I x) (idB (G (D x)) v)=v) /\
    (forall v, idB (G (D x)) (idB (I x) v)=v).
  move=> _; have [h1 [h2 _]] := hI x.
  split=> v; rewrite /idB !hom_of_linearE.
  - exact: h1 v.
  - exact: h2 v.
exact: (@norm_class_higher_operator_inverse_field R V V V B B NV NV NV GV GV GV
  idB NB idB NB (@euclidean_hom_operator_space R m m)
  (@euclidean_hom_operator_space R m m) M M ev MN ev MN hM hM A
  (fun x=>G (D x)) I k hInv (mk2_graph_metric_class hD)).
Qed.
End ReachGraphMetricInverse.
