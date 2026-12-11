(** Federer (1969), 5.2.1, p. 532, and 5.2.3, p. 536:
    the actual Hilbert L² pairing has the Cauchy bound
    needed for the two weak-equation source terms. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import TensorUP RealNormUP NormMetric InnerProductUP InnerNorm
  InnerMetric InnerNormInequalities HilbertFormCompactness LinearBasis
  FiniteInnerPairingMeasurable MeasureStepIntegralIdentification
  PartialFunctionUP PartialFunctionPair PartialFunctionBinaryOperation
  PartialAbsolutePartsGraph PartialExtendedOrderLoci PartialNormProduct
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP
  MeasurableGraphEquivalence MeasureIntegralUP MeasureAbsoluteSummability
  MeasureIntegralAbsolute MeasureIntegralComparison MeasureHolderNormProduct EllipticL2.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_l2_pairing_bound]: the bound for
    the two source pairings in the cutoff estimate on p. 536
    of Federer 5.2.3, by 1.7.2 and 2.4.14. The domains of
    both partial fields remain untouched. *)
Theorem elliptic_l2_pairing_bound (R : realType) (X : choiceType)
    (V : lmodType R) (B : V -> V -> R) (hB : is_inner_product B)
    d (e : 'I_d -> V) (he : is_basis e)
    (mu : set X -> \bar R) (hm : is_measure mu)
    (f g : partial_function X (inner_metric_space hB)) (a b : R) :
  is_measure_measurable_function mu f -> is_measure_measurable_function mu g ->
  elliptic_l2_norm mu f = a%:E -> elliptic_l2_norm mu g = b%:E ->
  exists c : R, elliptic_l2_pairing mu B f g c%:E /\ `|c| <= a*b.
Proof.
move=> hf hg ha hb.
pose N := inner_norm hB.
pose hN := inner_norm_real_norm hB.
pose F := elliptic_inner_product_field B f g.
have hTwo : (1 <= 2 :> R) by rewrite ler1n.
have hConj : (2^-1 + 2^-1 = 1 :> R).
  transitivity ((2:R)^-1 * (1 + 1)); first by rewrite mulrDr !mulr1.
  have hE : (1 + 1 = 2 :> R) by ring.
  by rewrite hE mulVf // pnatr_eq0.
have [s [_ [hs hsC]]] := @measure_holder_finite_norms R X V V N N hN hN
  mu hm 2%R 2%R a b f g hTwo hTwo hConj
  (elliptic_inner_norm_measurable hm hf) (elliptic_inner_norm_measurable hm hg) ha hb.
have hReal := @finite_inner_pairing_measurable R X V B hB d e he mu hm f g hf hg.
have hRealE := measurable_partial_real_embedding hm hReal.
have hF : is_measure_measurable_function mu F.
  apply: (measurable_function_graph_equivalent _ hRealE)=> x z.
  split.
  - move=> [t [[p [hp ht]] hz]].
    exists p; split; first exact: hp.
    split; first by [].
    exact: (eq_trans (congr1 (@EFin R) ht) hz).
  - move=> [[u v] [[hu hv] [_ hz]]].
    exists (B u v); split; last exact: hz.
    by exists (u,v); split.
have hCommon := measure_almost_everywhere_and hm
  (measurable_function_domain hf) (measurable_function_domain hg).
have hDom : measure_almost_everywhere mu (partial_extended_le_locus
    (partial_extended_function_absolute_value F) (partial_norm_product N N f g)).
  apply: (measure_almost_everywhere_mono hm _ hCommon)=> x [[u hu] [v hv]].
  exists (`|B u v|)%:E, (N u * N v)%:E; split.
  - exists (B u v)%:E; split.
    + exists (u,v); by repeat split.
    + by rewrite abse_EFin.
  - split.
    + apply/(@partial_norm_product_graph R X V V N N hN hN f g).
      by exists u,v; repeat split.
    + rewrite lee_fin; exact: inner_cauchy.
have hSummable : is_measure_summable mu (partial_norm_product N N f g) by exists s.
have [[c hc] _] := @measure_dominated_summable R X mu hm _ _ hF hSummable hDom.
have [v [hv hcv]] := @measure_integral_absolute_bound R X mu hm _ _ hc.
have hvs := @measure_integral_monotone R X mu hm _ _ _ _ hv hs hDom.
have h := le_trans hcv hvs.
rewrite abse_EFin lee_fin in h.
exists c; split; first exact: hc.
exact: le_trans h hsC.
Qed.
