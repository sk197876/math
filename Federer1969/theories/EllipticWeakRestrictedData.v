(** Federer (1969), 5.2.3, p. 536: the given L² data on U
    have finite norms on each smaller ball, by the
    restriction and Hilbert-norm conventions of 2.4 and 5.2.1. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness InnerOwnNormTopology HomeomorphismUP
  MeasureUP MeasureRestriction MeasureRestrictionSupport MeasureLpMembershipUP
  MeasurableFunctionUP MeasurablePostcomposition MeasurableGraphEquivalence
  BorelFunctionBasic MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP PartialZeroExtension MeasurableZeroExtension
  EllipticL2 EllipticRestrictedL2 EllipticL2Domination.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section WeakRestrictedData.
Variable R : realType.
Variable X : choiceType.
Variable V : lmodType R.
Variable B : V -> V -> R.
Hypothesis hB : is_inner_product B.
Local Notation J := (inner_metric_space hB).
Local Notation N := (inner_norm hB).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation T := (real_norm_metric_space hN).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable F : partial_function X J.

(** Source for [elliptic_lp2_hilbert_data]: the L² source
    membership in Federer 5.2.3, p. 536, gives a finite
    actual norm in the Hilbert convention of 5.2.1, p. 532. *)
Lemma elliptic_lp2_hilbert_data :
  @is_measure_lp_function R X V N hN mu 2%R F ->
  is_measure_measurable_function mu F /\
  exists a : R, elliptic_l2_norm mu F = a%:E /\ 0 <= a.
Proof.
move=> [_ [hF [hFfin _]]].
have hJ := @measurable_function_borel_postcomposition R X T J mu hm F
  (fun x : T => (x : J)) hF.1
  (continuous_borel_function (homeomorphism_inverse_continuous (inner_own_norm_homeomorphism hB))).
have hMeas : is_measure_measurable_function mu F.
  apply: (@measurable_function_graph_equivalent R X J mu _ _ _ hJ)=> x y.
  split; first by move=> [z [hz <-]].
  by move=> hy; exists y.
split; first exact: hMeas.
have hNorm0 := elliptic_l2_norm_nonnegative hm hMeas.
have hFin : elliptic_l2_norm mu F \is a fin_num.
  by rewrite (ge0_fin_numE hNorm0); exact: hFfin.
exists (fine (elliptic_l2_norm mu F)); split; first exact: esym (fineK hFin).
by move: hNorm0; rewrite -{1}(fineK hFin) lee_fin.
Qed.

(** Source for [elliptic_l2_restriction_finite]: localizing
    a given L² field to a ball in Federer 5.2.3, p. 536.
    The norm can only decrease under the restriction. *)
Theorem elliptic_l2_restriction_finite (S : set X) (a : R) :
  measure_measurable mu S ->
  is_measure_measurable_function mu F ->
  elliptic_l2_norm mu F = a%:E ->
  exists b : R, elliptic_l2_norm (measure_restrict mu S) F = b%:E /\ 0 <= b /\ b <= a.
Proof.
move=> hS hF ha.
pose G := @partial_function_zero_extension X J 0 S F.
have hG := @measurable_zero_extension R X J mu hm 0 S F hS hF.
have hDom : measure_almost_everywhere mu [set x | exists v w : J,
    partial_function_graph G x v /\ partial_function_graph F x w /\ N v <= 1*N w].
  apply: (measure_almost_everywhere_mono hm _ (measurable_function_domain hF)).
  move=> x [w hw]; case: (pselect (S x))=> hx.
  - exists w,w; split; first by apply/partial_function_zero_extension_graph; left.
    by split=> //; rewrite mul1r.
  exists 0,w; split; first by apply/partial_function_zero_extension_graph; right.
  split=> //; rewrite inner_norm0 mul1r; exact: inner_norm_nonnegative.
have [b [hb [hb0 hbA]]] := @elliptic_l2_domination_finite R X V V B B hB hB
  mu hm G F 1 a ltr01 hG hF ha hDom.
rewrite (@elliptic_l2_norm_zero_extension R X V B hB mu hm S F hS hF) in hb.
exists b; split=> //; split=> //.
by rewrite mul1r in hbA.
Qed.

(** Source for [elliptic_l2_nested_restriction]: the ball
    lies in U in Federer 5.2.3, p. 536, so a prior
    restriction to U has no effect on the ball norm. *)
Lemma elliptic_l2_nested_restriction (S K : set X) :
  K `<=` S ->
  elliptic_l2_norm (measure_restrict (measure_restrict mu S) K) F =
    elliptic_l2_norm (measure_restrict mu K) F.
Proof.
move=> hK.
have hE : measure_restrict (measure_restrict mu S) K = measure_restrict mu K.
  apply: funext=> L; rewrite /measure_restrict.
  exact: (@measure_restrict_subset_value R X mu S (K `&` L) (fun x hx => @hK x hx.1)).
by rewrite hE.
Qed.
End WeakRestrictedData.
