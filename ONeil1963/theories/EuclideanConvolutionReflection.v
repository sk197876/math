(** O'Neil (1963), Lemma 1.5 for ordinary Euclidean convolution.
    The section y mapped to g(x-y) has the distribution of g.
    The change of variable is reflection followed by translation. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric Hom
  EuclideanLebesgueDimensions EuclideanLebesgueLinear EuclideanLebesgueTranslation
  EuclideanAdditiveGroup OrthogonalMaps MeasureBijectionUP MeasureBijectionLaws MeasurePushforward.
From ONeil1963 Require Import DistributionRearrangement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EuclideanConvolutionReflection.
Variables (R : realType) (m : nat).
Local Notation V := (R_n R m).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation Leb := (@euclidean_lebesgue_measure R m).

Theorem oneil_1_5_operand_reflection_bijection (x : X) :
  is_measure_bijection Leb Leb (fun y : X => (x-y : X)) (fun y : X => (x-y : X)).
Proof.
pose neg : Hom V V := @HomMap R V V (fun y : V => -y)
  (ltac:(by apply/asboolP=> c a b; rewrite opprD scalerN)).
have orthogonal : is_orthogonal_map (@euclidean_inner_product R m) (@euclidean_inner_product R m) (hom_as_linear neg).
  move=> a b; change (euclidean_inner_product (-a) (-b)=euclidean_inner_product a b).
  rewrite /euclidean_inner_product.
  by apply: eq_bigr=> i _; rewrite !ffunE mulrNN.
have reflection : is_measure_bijection Leb Leb (fun y : X => (-y : X)) (fun y : X => (-y : X)).
  constructor=> [y|y|]; try by rewrite opprK.
  apply: funext=> S; rewrite /measure_pushforward.
  exact: (@euclidean_orthogonal_pushforward R m (hom_as_linear neg) orthogonal S).
have shift := @euclidean_lebesgue_translation_bijection R m x.
apply: (measure_bijection_ext (measure_bijection_compose reflection shift))=> y.
- by [].
by change (-(-x+y)=x-y); rewrite opprD opprK.
Qed.

Theorem oneil_1_5_operand_reflection_distribution (g : X -> R) (x : X) (v : R) :
  oneil_1_2_distribution Leb (fun y : X => g (x-y)) v=oneil_1_2_distribution Leb g v.
Proof.
have measure_reflection := measure_bijection_pushforward (oneil_1_5_operand_reflection_bijection x).
exact: (congr1 (fun mu => mu [set z : X | v < `|g z|]) measure_reflection).
Qed.

End EuclideanConvolutionReflection.
