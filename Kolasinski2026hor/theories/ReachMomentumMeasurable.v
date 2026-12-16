(** MK2, Corollary 3.17. In the weak energy equation the
    momentum and its right hand side are measurable, by
    their finite continuous-coefficient coordinate sums. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology normedtype.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP NormMetric RealMetricBackground HilbertFormCompactness
  EuclideanDistributionMeasureContext EuclideanCoordinateTopology FiniteCoordinates
  PartialFunctionBasic MeasureUP MeasurableFunctionUP MeasurableTotalBasic
  BorelFunctionBasic BVCurveMeasurable LebesgueScalarMeasure
  TotalScalarLpUP TotalScalarMeasurability.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachMomentumMeasurable.
Variable R : realType.
Local Notation U := (real_line_metric R).
Local Notation mu := (@lebesgue_scalar_measure R).
Local Notation hm := (@lebesgue_scalar_is_measure R).
Local Notation Meas f := (is_measure_measurable_function mu (total_scalar_function f)).

Lemma mk2_measurable_scalar_of_continuous (f : U -> U) :
  continuous f -> Meas f.
Proof.
move=> hf; apply: (@real_total_scalar_measurable R U mu hm f).
exact (@borel_map_measure_measurable R [the topologicalType of U] [the topologicalType of U]
  mu f hm (lebesgue_scalar_borel_regular R) (continuous_borel_function hf)).
Qed.

Lemma mk2_measurable_scalar_add (f g : U -> R) :
  Meas f -> Meas g -> Meas (fun t=>f t+g t).
Proof.
move=> hf hg.
apply: (@total_scalar_continuous_binary_operation R U mu hm f g
  (fun p:U*U=>p.1+p.2) _ hf hg).
change (continuous (fun p:R^o*R^o=>p.1+p.2)); exact: add_continuous.
Qed.

Lemma mk2_measurable_scalar_mul (f g : U -> R) :
  Meas f -> Meas g -> Meas (fun t=>f t*g t).
Proof.
move=> hf hg.
apply: (@total_scalar_continuous_binary_operation R U mu hm f g
  (fun p:U*U=>p.1 * p.2) _ hf hg).
change (continuous (fun p:R^o*R^o=>p.1 * p.2)).
move=> p; apply: cvgM; [exact: cvg_fst|exact: cvg_snd].
Qed.

Lemma mk2_measurable_scalar_finite_sum (I : finType) (f : I -> U -> R) :
  (forall i, Meas (f i)) -> Meas (fun t=>\sum_i f i t).
Proof.
move=> hf.
change (Meas (fun t=>\sum_(i<-index_enum I) f i t)).
elim: (index_enum I)=> [|i s ih].
- have -> : (fun t:U=>\sum_(j<-([::]:seq I)) f j t)=(fun _:U=>(0:R)).
    by apply: funext=> t; rewrite big_nil.
  apply: mk2_measurable_scalar_of_continuous; exact: cst_continuous.
- have -> : (fun t:U=>\sum_(j<-i::s) f j t)=(fun t=>f i t+\sum_(j<-s) f j t).
    by apply: funext=> t; rewrite big_cons.
  exact: mk2_measurable_scalar_add (hf i) ih.
Qed.

Variable m : nat.
Local Notation V := (R_n R m).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation VM := (real_norm_metric_space (inner_norm_real_norm hV)).
Local Notation VX := (inner_metric_space hV).
Local Notation IP := (@euclidean_inner_product R m).
Local Notation e := (@coordinate_basis R m).

Lemma mk2_measurable_path_coordinate (v : U -> VM) i :
  is_measure_measurable_function mu (partial_function_total v) -> Meas (fun t=>v t i).
Proof.
move=> hv; apply: (@real_total_scalar_measurable R U mu hm (fun t=>v t i)).
have hi : continuous (fun z : VM=>(z i:U)).
  move=> z; exact: continuous_comp (@euclidean_distribution_norm_to_inner R m z)
    (@euclidean_coordinate_continuous R m i (z:VX)).
exact (@measurable_total_borel_postcomposition R U [the topologicalType of VM]
  [the topologicalType of U] mu hm v (fun z=>z i) hv (continuous_borel_function hi)).
Qed.

Lemma mk2_graph_momentum_measurable (A : U -> Hom V V) (v : U -> V) i :
  (forall j, continuous (fun t:U=>(A t (e j) i:U))) ->
  (forall j, Meas (fun t=>v t j)) ->
  Meas (fun t=>A t (v t) i).
Proof.
move=> hC hV.
have hEq : (fun t=>A t (v t) i) = (fun t=>\sum_j v t j * A t (e j) i).
  apply: funext=> t.
  rewrite -{1}(euclidean_coordinate_expansion (v t)) (linear_sum (hom_as_linear (A t))) /= sum_ffunE.
  by apply: eq_bigr=> j _; rewrite linearZ /= ffunE.
rewrite hEq; apply: mk2_measurable_scalar_finite_sum=> j.
exact: mk2_measurable_scalar_mul (hV j) (mk2_measurable_scalar_of_continuous (hC j)).
Qed.

Lemma mk2_graph_momentum_derivative_measurable (A : U -> Hom V V) (v : U -> V) :
  (forall i j, continuous (fun t:U=>(A t (e j) i:U))) ->
  (forall j, Meas (fun t=>v t j)) ->
  Meas (fun t=>IP (v t) (A t (v t))/2).
Proof.
move=> hC hV; apply: mk2_measurable_scalar_mul.
- apply: mk2_measurable_scalar_finite_sum=> i.
  exact: mk2_measurable_scalar_mul (hV i) (mk2_graph_momentum_measurable (hC i) hV).
- apply: mk2_measurable_scalar_of_continuous; exact: cst_continuous.
Qed.
End ReachMomentumMeasurable.
