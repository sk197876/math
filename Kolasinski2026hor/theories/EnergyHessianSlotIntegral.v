(** MK2, Lemma 6.16, pp. 21–22.
    The Hessian slot on the segment is the pointwise limit of
    continuous directional difference quotients. The operator bound
    gives its finite Lebesgue integral on the parameter interval. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanHomInnerCharts
  InnerNorm HilbertFormCompactness RealNormUP RealMetricBackground NormMetric
  NormDifferentialUP NormOpenDomainLaws NormDifferentialLocal NormDifferentialDirectional
  NormDifferentialAffineLine NormClassOneUP NormClassZeroTopology NormClassZeroWhole
  NormDirectionalQuotientContinuity NormedPuncturedSequenceLimit
  ScalarNormExtendedEmbedding LocalUniquenessExample SymmetricForms SymmetricOperatorNorm
  SymmetricFormWords SymmetricFormListSlots EllipticSystemForms
  LebesgueScalarMeasure LebesgueCharacteristicQuotients
  ExtendedRealOrderTopology MeasureUP MeasureSubsetIntegral MeasureIntegralUP MeasurableFunctionUP MeasurableGraphEquivalence
  MeasureAlmostUP MeasureAlmostBasic MeasurableTotalLimits
  MeasurableRealEmbedding ContinuousDerivativeMeasurable
  MeasurableZeroExtension PartialFunctionUP PartialFunctionBasic PartialZeroExtension
  BoundedSubsetSummability CharacteristicFunctionSealed CharacteristicFunctionUP
  SummableRealFunctionUP.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HessianSlot.
Variables (R : realType) (m k : nat).
Local Notation H := (Hom (R_n R m) (R_n R k)).
Local Notation N := (inner_norm (@euclidean_hom_inner_productP R m k)).
Local Notation hN := (inner_norm_real_norm (@euclidean_hom_inner_productP R m k)).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation B := (S_m H R^o 2).
Local Notation T := (real_line_metric R).
Local Notation Tnorm := (real_norm_metric_space GS).
Local Notation Hnorm := (real_norm_metric_space hN).
Local Notation opnorm := (@symmetric_operator_norm R H R^o N hN.1 NS 2).
Local Notation mu := (@lebesgue_scalar_measure R).
Local Notation hm := (@lebesgue_scalar_is_measure R).
Local Notation I := ([set t : T | (t : R) \in `[0,1]]).

Lemma mk2_6_16_hessian_slot_on_line (dF : H -> Hom H R^o) (Hess : H -> B)
    (s v u w : H) (L : H -> Hom H R^o) (M : R) :
  0 <= M ->
  (forall z, (opnorm (Hess z) <= M%:E)%E) ->
  (forall z, has_norm_differential N NS setT (fun q => dF q w) z (L z)) ->
  (forall z q, L z q = elliptic_form_value (Hess z) q w) ->
  exists a : R, is_measure_subset_integral mu I
    (real_total_integrand (fun t : T => elliptic_form_value (Hess (s+t*:v)) u w)) a%:E.
Proof.
move=> hM0 hM hD hL.
pose g (z : H) := dF z w.
pose d (t : T) := (elliptic_form_value (Hess (s+t*:v)) u w : T).
have hZero : norm_class_zero N NS setT g.
  move=> z _; split.
  - exact: norm_full_domain_interior.
  exact: (@norm_differential_continuous_at R H R^o N NS GS setT g z (L z) (hD z)).
have hg : continuous (fun z : Hnorm => (g z : Tnorm)).
  by move=> z; exact: (@norm_class_zero_continuous_at R H R^o N NS hN GS setT g z hZero Logic.I).
pose r (n : nat) := ((n.+1%:R : R)^-1).
pose Q (e : R) (z : H) := e^-1 *: (g (z+e*:u)-g z).
pose q n (t : T) := (Q (r n) (s+t*:v) : T).
have hq n : is_measure_measurable_function mu (partial_function_total (q n)).
  apply: (@continuous_map_measure_measurable R T T mu _ hm (@lebesgue_scalar_borel_regular R)).
  have hQ := @norm_directional_quotient_continuous R H R^o N NS hN GS g u hg (r n).
  have h0 := @norm_continuous_whole_class_zero R H R^o N NS hN GS (Q (r n)) hQ.
  have hA := @norm_class_zero_along_affine_line R H R^o N NS hN
    setT (Q (r n)) s v h0.
  move=> t.
  have hc := @norm_class_zero_continuous_at R R^o R^o NS NS GS GS setT
    (fun p => Q (r n) (s+p*:v)) t hA Logic.I.
  exact: (continuous_comp (continuous_comp (@scalar_line_to_norm_continuous R t) hc)
    (@scalar_norm_to_line_continuous R (q n t))).
have hConv t : (fun n => q n t) @ \oo --> d t.
  have hDir := norm_differential_directional_limit hN GS (hD (s+t*:v)) u.
  have hSeq := @punctured_norm_limit_reciprocal_sequence R R^o NS GS
    (fun e => Q e (s+t*:v)) (L (s+t*:v) u) hDir.
  rewrite hL in hSeq.
  apply: (@continuous_cvg nat Tnorm T _ _
    (fun n => (Q (r n) (s+t*:v) : Tnorm)) (fun x : Tnorm => (x : T)) (d t)).
  - exact: (@scalar_norm_to_line_continuous R (d t)).
  exact: hSeq.
have hDMeas := @measurable_total_functions_almost_limit R T
  [the metricType R of T] mu hm q d setT hq (measure_almost_everywhere_true hm)
  (fun t _ => hConv t).
have hMeas : is_measure_measurable_function mu (real_total_integrand d).
  have h := @measurable_total_real_embedding R T mu hm d hDMeas.
  apply: (measurable_function_graph_equivalent _ h)=> x z.
  by rewrite real_total_integrand_graph.
pose C := M*N u*N w.
have hC : 0 <= C by rewrite /C !mulr_ge0 ?inner_norm_nonnegative.
have hBound a : `|d a| <= C.
  have h := @symmetric_form_word_norm_bound R H R^o N NS hN GS.1 2
    (Hess (s+a*:v)) M (hM (s+a*:v)) [:: u; w] erefl.
  rewrite !big_cons big_nil mulr1 mulrA in h.
  have e : sform_words (Hess (s+a*:v)) [:: u; w] = d a.
    exact: (@sform_wordsE R H R^o 2 (Hess (s+a*:v)) [tuple u; w]).
  by rewrite e in h.
have hI := @lebesgue_closed_test_interval_measurable R 0 1.
have hMass : (mu I < +oo)%E by rewrite lebesgue_scalar_segment ?ler01 ?subr0 ?ltry.
pose chi := @CharacteristicFunction.value R T I.
have hChi := @CharacteristicFunction.laws R T I.
pose F := partial_function_zero_extension (0 : extended_real_line R) I (real_total_integrand d).
have hF := @measurable_zero_extension R T (extended_real_line R) mu hm 0%E I _ hI hMeas.
have hFB : measure_almost_everywhere mu
    [set x : T | exists z : R, partial_function_graph F x z%:E /\ `|z| <= C*chi x].
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ (measure_almost_everywhere_true hm))=> x _.
  case: (pselect (I x))=> hx.
  - exists (d x); split.
    + rewrite /F partial_function_zero_extension_graph real_total_integrand_graph.
      by left.
    by rewrite /chi (characteristic_on_set hChi hx) mulr1.
  exists 0; split.
  - rewrite /F partial_function_zero_extension_graph.
    by right.
  by rewrite /chi (characteristic_off_set hChi hx) mulr0 normr0.
exact: (@bounded_supported_partial_summable R T mu F I chi C hm hI hMass hChi hC hF hFB).
Qed.
End HessianSlot.
