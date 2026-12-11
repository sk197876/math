(** Federer (1969), 5.2.3, p. 536: split the two source
    pairings in the cutoff computation without extending
    the domains of the given L² fields. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import TensorUP Bilinear RealNormUP NormMetric
  PartialFunctionUP PartialFunctionBasic PartialFunctionPair PartialFunctionBinaryOperation
  PartialFunctionSourcePostcomposition PartialSmoothingConvolutionUP
  ExtendedRealOrderTopology PartialExtendedArithmetic
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralAddition MeasureIntegralAlmostEquality MeasurableFunctionUP EllipticL2 EllipticPairingGraphs.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section WeakSourceSplit.
Variable R : realType.
Variable X : choiceType.
Variable V : lmodType R.
Variable N : V -> R.
Hypothesis hN : is_real_norm N.
Local Notation T := (real_norm_metric_space hN).
Variable B : V -> V -> R.
Hypothesis hB : @TensorUP.bilinear R V V R^o B.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable S : set X.
Hypothesis hS : measure_almost_everywhere mu S.
Variable Omega : partial_function X T.
Hypothesis hOm : is_measure_measurable_function mu Omega.
Variable phi : X -> R.
Local Notation weighted := (partial_scalar_vector_weight phi Omega).
Local Notation pair := (fun a (f : X -> V) =>
  elliptic_inner_product_field B a (partial_function_total f)).

(** Source for [elliptic_weak_gradient_pairing_split]: the
    equality between the original Omega term and the two
    cutoff-gradient terms in Federer 5.2.3, p. 536. *)
Theorem elliptic_weak_gradient_pairing_split (Q P D : X -> V) (p q : R) :
  (forall x, S x -> Q x = phi x *: (P x + D x)) ->
  elliptic_l2_pairing mu B weighted (partial_function_total P) p%:E ->
  elliptic_l2_pairing mu B weighted (partial_function_total D) q%:E ->
  elliptic_l2_pairing mu B Omega (partial_function_total Q) (p+q)%:E.
Proof.
move=> hQ hp hq.
have hSummed := @measure_integral_add R X mu hm (pair weighted P) (pair weighted D)
  p%:E q%:E (p+q)%:E hp hq erefl.
apply: (@measure_integral_almost_equal R X mu hm _ _ _ hSummed).
have hDom := measure_almost_everywhere_and hm hS (measurable_function_domain hOm).
apply: (measure_almost_everywhere_mono hm _ hDom)=> x [hx [w hw]].
have hwPhi : partial_function_graph weighted x (phi x *: w).
  by exists w.
have hEval : B (phi x *: w) (P x) + B (phi x *: w) (D x) =
    B w (Q x).
  rewrite (hQ x hx) (bilZr hB) (bilDr hB) !(bilZl hB).
  change (phi x * B w (P x) + phi x * B w (D x) =
          phi x * (B w (P x) + B w (D x))).
  by rewrite mulrDr.
exists (B w (Q x))%:E; split.
- apply/partial_extended_function_add_graph.
  exists (B (phi x *: w) (P x))%:E,(B (phi x *: w) (D x))%:E.
  split.
  + apply/elliptic_right_total_pairing_graph; by exists (phi x *: w).
  + split.
    * apply/elliptic_right_total_pairing_graph; by exists (phi x *: w).
    * by rewrite -hEval.
- apply/elliptic_right_total_pairing_graph; by exists w.
Qed.

(** Source for [elliptic_weak_source_pairing_transfer]:
    the factor phi in the scalar-weighted chi term moves
    from the total test to the source, Federer 5.2.3, p. 536. *)
Theorem elliptic_weak_source_pairing_transfer (P Q : X -> V) (p : R) :
  (forall x, S x -> Q x = phi x *: P x) ->
  elliptic_l2_pairing mu B weighted (partial_function_total P) p%:E ->
  elliptic_l2_pairing mu B Omega (partial_function_total Q) p%:E.
Proof.
move=> hQ hp.
apply: (@measure_integral_almost_equal R X mu hm _ _ _ hp).
have hDom := measure_almost_everywhere_and hm hS (measurable_function_domain hOm).
apply: (measure_almost_everywhere_mono hm _ hDom)=> x [hx [w hw]].
have hwPhi : partial_function_graph weighted x (phi x *: w).
  by exists w.
exists (B w (Q x))%:E; split.
- apply/elliptic_right_total_pairing_graph.
  exists (phi x *: w); split=> //.
  by rewrite (hQ x hx) (bilZr hB) (bilZl hB).
- apply/elliptic_right_total_pairing_graph; by exists w.
Qed.
End WeakSourceSplit.
