(** Federer (1969), 4.5.9(23), p. 484, used in
    4.5.15, p. 511, when n=1. A measurable function
    with a finite essential bound and finite support
    has all finite power integrals. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal.
From Federer Require Import RealNormUP NormMetric RealPower TotalScalarLpUP
  TotalScalarSupport MeasureLpNorm MeasurableNormPower MeasurableGraphEquivalence
  MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureAlmostUP
  MeasureAlmostBasic MeasureAbsoluteSummability MeasureFiniteCharacteristicIntegral
  CountablyMeasurableUP CountablyMeasurableBasic CountablyMeasurableSubsets MeasurableFunctionUP
  CharacteristicFunctionUP CharacteristicFunctionSealed PartialFunctionUP
  PartialNormPower ExtendedRealOrderTopology PartialAbsolutePartsGraph PartialExtendedOrderLoci SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [subgraph_morrey_supported_bounded_lp]:
    finite bounded-support functions in Federer 2.4.12,
    pp. 86–87, entered by the characteristic majorant
    of 2.4.4(6), p. 82. The essential bound comes
    from 4.5.9(23), p. 484, in dimension one. *)
Lemma subgraph_morrey_supported_bounded_lp
    (R : realType) (X : choiceType) (mu : set X -> \bar R) (hm : is_measure mu)
    (p : R) (f : X -> R) (K : set X) (V M : R) :
  1 <= p -> is_measure_measurable_function mu (total_scalar_function f) ->
  measure_measurable mu K -> mu K = V%:E ->
  (forall x, ~ K x -> f x = 0) ->
  0 <= M -> measure_almost_everywhere mu [set x | `|f x| <= M] ->
  total_scalar_lp mu p%:E f.
Proof.
move=> hp hf hK hV hOff hM hAlmost.
have hp0 : 0 < p := lt_le_trans ltr01 hp.
pose I := partial_norm_power (fun z : R => `|z|) p (total_scalar_function f).
pose a := real_power (M+1) p.
have hM1 : 0 < M+1 by rewrite ltr_pwDr.
have ha : 0 < a := real_power_strictly_positive p hM1.
pose s := @CharacteristicFunction.value R X K.
have hs := @CharacteristicFunction.laws R X K.
have hMajor := @measure_positive_characteristic_integral R X mu hm K s a hs hK ha.
rewrite hV -EFinM in hMajor.
have hI := @measurable_norm_positive_power R X R^o (fun z : R => `|z|)
  (@scalar_absolute_value_norm R) mu hm p (total_scalar_function f) hp0 hf.
have hDom : measure_almost_everywhere mu (partial_extended_le_locus
    (partial_extended_function_absolute_value I) (real_total_integrand (fun x => a*s x))).
  apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hAlmost)=> x hx.
  have hP : partial_function_graph I x (real_power `|f x| p)%:E.
    by exists (f x).
  exists (real_power `|f x| p)%:E, (a*s x)%:E; split.
    exists (real_power `|f x| p)%:E; split=> //.
    by rewrite abse_EFin (ger0_norm (real_power_nonnegative _ _)).
  split; first exact/real_total_integrand_graph.
  rewrite lee_fin /s; case: (pselect (K x))=> hX.
  - rewrite (characteristic_on_set hs hX) mulr1 /a.
    have hMM : M <= M+1 by rewrite lerDl.
    exact: (@real_power_monotone R _ _ p (normr_ge0 _) (le_trans hx hMM) hp0).
  - by rewrite (characteristic_off_set hs hX) mulr0 (hOff x hX) normr0
      real_power_zero_base ?gt_eqF.
have [D hD] := (@measure_dominated_summable R X mu hm I _ hI
  (ex_intro _ (a*V) hMajor) hDom).1.
have hNorm := @measure_lp_norm_of_integral R X R^o (fun z : R => `|z|)
  (@scalar_absolute_value_norm R) mu p (total_scalar_function f) D%:E hm hp hf hD.
split; first by rewrite lee_fin.
split=> //; split.
- change (@measure_lp_norm R X R^o mu (fun z : R => `|z|%R) p (total_scalar_function f)< +oo)%E.
  by rewrite hNorm; exact: ltry.
- constructor=> //.
  apply: (@measurable_subset_countably_measurable R X mu hm _ K
    (@total_scalar_nonzero_locus_measurable R X mu hm f hf)).
  + move=> x [z [hz hn]]; apply: contrapT=> hx.
    have ex : f x = z := hz.
    by move: hn; rewrite -ex hOff.
  + apply: (finite_measurable_set_countably_measurable hK).
    by rewrite hV; exact: ltry.
Qed.
