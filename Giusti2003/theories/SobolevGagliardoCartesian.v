(** Giusti (2003), Lemma 3.3, p. 91. For two factors the two
    omitted-coordinate functions depend on separate scalar variables.
    The inductive step uses the existing Cartesian identification
    of the head coordinate and the remaining coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanCoordinateSplit EuclideanHeadSectionIntegral EuclideanBlockCoordinates
  EuclideanSeparatedIntegral EuclideanLebesgueDimensions FiniteCoordinates LebesgueScalarMeasure
  ProductMeasure MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  SummableRealFunctionUP InjectivePushforwardIntegral.
From Giusti2003 Require Import SobolevOmittedCoordinate.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevGagliardoCartesian.
Variable R : realType.
Local Notation E n := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb n := (@euclidean_lebesgue_measure R n).
Local Notation hLeb n := (@euclidean_lebesgue_is_measure R n).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation hL1 := (@lebesgue_scalar_is_measure R).
Local Notation I mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation omit d i x := (@giusti_3_3_omit_coordinate R d i x).

Lemma giusti_3_3_head_product_to_euclidean n (f : E n * R -> R) a :
  I (product_measure (hLeb n) hL1) f a -> I (Leb n.+1) (fun x => f (@euclidean_split R n x)) a.
Proof.
move=> hF.
have hInj := can_inj (@euclidean_splitK R n).
have hIff := @injective_pushforward_integral_iff R (E n.+1) (E n * R)%type
  (Leb n.+1) (hLeb n.+1) (@euclidean_split R n) (real_total_integrand f) hInj a%:E.
rewrite euclidean_head_split_measure in hIff.
exact: (measure_integral_graph_equivalent (fun x z => iff_refl _) (hIff.2 hF)).
Qed.

Lemma giusti_3_3_two_factors (f : 'I_2 -> E 1 -> R) (a : 'I_2 -> R) :
  (forall j, I (Leb 1) (f j) (a j)) ->
  I (Leb 2) (fun x => \prod_(i < 2) f i (omit 1%N i x)) (\prod_(i < 2) a i).
Proof.
move=> hF.
pose one := lift ord0 (ord0 : 'I_1).
have h := @euclidean_separated_integral R 1 1 (f one) (f ord0) (a one) (a ord0) (hF one) (hF ord0).
rewrite big_ord_recl big_ord1 mulrC -/one.
apply: (@measure_integral_graph_equivalent R (E 2) (Leb 2) _ _ _ _ h)=> x z.
rewrite !real_total_integrand_graph big_ord_recl big_ord1 mulrC -/one.
have e1 : omit 1%N one x = (@euclidean_block_split R 1 1 x).1.
  apply/ffunP=> j; rewrite /giusti_3_3_omit_coordinate /euclidean_block_split !ffunE.
  have -> : j=ord0 by exact: ord1.
  have -> : lift one (ord0 : 'I_1) = lshift 1 (ord0 : 'I_1) by apply: val_inj.
  by [].
have e0 : omit 1%N ord0 x = (@euclidean_block_split R 1 1 x).2.
  apply/ffunP=> j; rewrite /giusti_3_3_omit_coordinate /euclidean_block_split !ffunE.
  have -> : j=ord0 by exact: ord1.
  have -> : lift ord0 (ord0 : 'I_1) = rshift 1 (ord0 : 'I_1) by apply: val_inj.
  by [].
by rewrite e1 e0.
Qed.
End SobolevGagliardoCartesian.
