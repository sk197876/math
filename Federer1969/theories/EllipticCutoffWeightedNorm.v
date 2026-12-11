(** Federer (1969), 5.2.3, p. 536: multiplying an original
    source field by a unit cutoff bounds its whole norm
    by the original local ball norm. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormMetricJointScale
  InnerProductUP InnerMetric InnerNorm InnerOwnNormTopology InnerNormTopologyAdapters
  HilbertFormCompactness HomeomorphismUP
  InnerSpaceCountableBase LinearBasis MeasureCoordinateTransport
  RealMetricBackground RealLineSeparability SeparableMetricBaseSealed
  PartialFunctionUP PartialFunctionBasic PartialFunctionPair PartialFunctionPostcomposition
  PartialFunctionSourcePostcomposition PartialSmoothingConvolutionUP PartialZeroExtension
  MeasureUP MeasurableFunctionUP MeasureAlmostBasic MeasureAlmostUP
  MeasureRestriction CountableBaseMeasurablePair
  MeasurablePostcomposition MeasurableGraphEquivalence MeasurableZeroExtension
  BorelFunctionBasic EllipticL2 EllipticRestrictedL2 EllipticL2Domination.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CutoffWeightedNorm.
Variable R : realType.
Variable X : choiceType.
Variable V : lmodType R.
Variable B : V -> V -> R.
Hypothesis hB : is_inner_product B.
Variable q : nat.
Variable e : 'I_q -> V.
Hypothesis he : is_basis e.
Local Notation J := (inner_metric_space hB).
Local Notation N := (inner_norm hB).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation NJ := (real_norm_metric_space hN).
Local Notation M := (real_line_metric R).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable phi : X -> R.
Hypothesis hPhi : is_measure_measurable_function mu (partial_function_total (fun x => (phi x : M))).
Variable F : partial_function X J.
Hypothesis hF : is_measure_measurable_function mu F.
Local Notation W := (@partial_scalar_vector_weight R X V N hN phi F).

(** Source for [elliptic_weighted_field_measurable]: the
    original partial source field in the estimate on p. 536
    of Federer 5.2.3 remains measurable after multiplication
    by the measurable scalar cutoff. *)
Lemma elliptic_weighted_field_measurable : @is_measure_measurable_function R X J mu W.
Proof.
have [D [hCount hDense]] := @real_line_countable_dense R.
pose O := @SeparableMetricBase.value R [the metricType R of M] D hCount hDense.
have hO := @SeparableMetricBase.laws R [the metricType R of M] D hCount hDense.
have [U hU] := @inner_space_countable_open_base R V B hB q e he.
have hHomeo := inner_own_norm_homeomorphism hB.
have hBack := homeomorphism_inverse_continuous hHomeo.
pose Bn := fun i => (fun z : NJ => (z : J)) @^-1` U i.
have hBn := @homeomorphic_countable_open_base J NJ (fun z : J=> (z : NJ))
  (fun z : NJ=> (z : J)) U (homeomorphism_left_inverse hHomeo)
  (homeomorphism_right_inverse hHomeo) (homeomorphism_continuous hHomeo) hBack hU.
have hFN := elliptic_inner_norm_measurable hm hF.
have hPair := @countable_base_measurable_pair R X M NJ mu
  (partial_function_total (fun x => (phi x : M))) F O Bn hm hO hBn hPhi hFN.
have hProduct := @measurable_function_borel_postcomposition R X
  [the topologicalType of (M*NJ)%type] NJ mu hm _ (fun p => (p.1*:p.2:NJ))
  hPair (continuous_borel_function (@real_norm_metric_joint_scale_continuous R V N hN)).
have hMeas := @measurable_function_borel_postcomposition R X NJ J mu hm _
  (fun z : NJ=> (z : J)) hProduct (continuous_borel_function hBack).
apply: (@measurable_function_graph_equivalent R X J mu _ _ _ hMeas)=> x z.
split.
- move=> [y [[[u v] [[hu hv] hy]] hz]].
  change (phi x=u) in hu.
  exists v; split; first exact: hv.
  rewrite -hu in hy.
  exact: eq_trans hy hz.
move=> [v [hv hz]]; exists (phi x*:v : NJ); split; last exact: hz.
exists (phi x,v); by split; first split.
Qed.

(** Source for [elliptic_cutoff_weighted_l2_bound]: the
    norm of phi times either L² source is bounded by the
    source norm on the ball, Federer 5.2.3, p. 536. *)
Theorem elliptic_cutoff_weighted_l2_bound (S : set X) (L a : R) :
  measure_measurable mu S ->
  0 < L -> (forall x, `|phi x| <= L) -> (forall x, ~ S x -> phi x=0) ->
  elliptic_l2_norm (measure_restrict mu S) F = a%:E ->
  exists v : R, @elliptic_l2_norm R X mu V B hB W = v%:E /\ 0 <= v /\ v <= L*a.
Proof.
move=> hS hL hBound hOff ha.
pose F0 := @partial_function_zero_extension X J 0 S F.
have hF0 := @measurable_zero_extension R X J mu hm 0 S F hS hF.
have hNorm0 := @elliptic_l2_norm_zero_extension R X V B hB mu hm S F hS hF.
rewrite ha in hNorm0.
apply: (@elliptic_l2_domination_finite R X V V B B hB hB mu hm W F0 L a
  hL elliptic_weighted_field_measurable hF0 hNorm0).
apply: (measure_almost_everywhere_mono hm _ (measurable_function_domain hF)).
move=> x [u hu].
have hW : partial_function_graph W x (phi x *: u) by exists u.
case: (pselect (S x))=> hx.
- exists (phi x*:u),u; split=> //; split.
  + apply/partial_function_zero_extension_graph; left; by split.
  + change (is_true (N (phi x *: u) <= L * N u)).
    rewrite inner_normZ.
    exact (ler_wpM2r (inner_norm_nonnegative hB u) (hBound x)).
exists (phi x*:u),(0:V); split=> //; split.
- apply/partial_function_zero_extension_graph; right; by split.
- by rewrite (hOff x hx) scale0r inner_norm0 mulr0.
Qed.
End CutoffWeightedNorm.
