(** Gilbarg and Trudinger (2001), §7.1 and Lemma 7.2, pp. 146–149.
    Approximate the indicator of a finite-measure set in the
    finite-exponent Lebesgue norm by a compact continuous cutoff. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra.
From mathcomp.analysis.normedtype_theory Require Import pseudometric_normed_Zmodule normed_module.
From Federer Require Import MeasureUP MeasureBasic MeasureFiniteClosure MeasureSplit
  RadonMeasureUP RadonBorelRegularity RadonApproximationBounds RadonCompactApproximation
  CompactSupportFunctionUP CompactCutoffUP LocalizedCompactCutoffUP LocalizedCompactCutoff
  RadonCompactScalarIntegral CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureCharacteristicIntegral MeasurableNormedCharacteristic
  RealNormUP NormMetric TotalScalarLpUP TotalScalarLpFiniteSeminorm
  SummableRealFunctionUP SummableRealNormed TotalScalarMeasurability FunctionLatticeUP
  MeasurableNormPower MeasurableGraphEquivalence MeasurableFunctionUP
  MeasureIntegralUP MeasureIntegralUniqueness MeasureNonnegativeIntegral
  PartialFunctionUP PartialFunctionBasic
  VectorDaniellPairingMeasurability RealTotalCharacteristicBounds RealPower.
From GT2001 Require Import PotentialLpHolder.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CharacteristicApproximation.
Variables (R : realType) (X : topologicalType).
Variable mu : set X -> \bar R.
Hypotheses (hm : is_measure mu) (hr : is_radon_measure mu).
Variables (p e : R).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation M f := (is_measure_measurable_function mu (total_scalar_function f)).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation P f := (fun x => real_power `|f x| p).
Local Notation ch A := (@CharacteristicFunction.value R X A).

Theorem gt_7_2_finite_characteristic_approximation (A : set X) :
  1 <= p -> 0 < e -> measure_measurable mu A -> (mu A < +oo)%E ->
  exists v : X -> R, compactly_supported_continuous_functions v /\
    L (fun x => v x-ch A x) /\ N (fun x => v x-ch A x) < e.
Proof.
move=> hp he hA hAf.
have hp0 : 0 < p := lt_le_trans ltr01 hp.
pose d := real_power e p.
have hd2 : 0 < d/2 by rewrite divr_gt0 ?ltr0n //; exact: real_power_strictly_positive he.
have [K [hK [hKA hAK]]] := radon_compact_approximation hm hr hA hAf hd2.
have [V [hV [hAV [hVf hVA]]]] := radon_finite_open_error hm hr hA hAf hd2.
have hKV : K `<=` V := fun x hx => hAV x (hKA x hx).
pose v := @localized_compact_cutoff R X K V (radon_hausdorff hr)
  (radon_locally_compact hr) hK hV hKV.
have hv := @localized_compact_cutoff_specification R X K V (radon_hausdorff hr)
  (radon_locally_compact hr) hK hV hKV.
have hcut := localized_compact_cutoff_laws hv.
have hCompact := compact_cutoff_function hcut.
pose f x := v x-ch A x.
pose E := V `\` K.
have hE := measure_measurable_difference hm (radon_open_measurable hr hV)
  (radon_compact_measurable hm hr hK).
have hCover : E `<=` (V `\` A) `|` (A `\` K).
  move=> x [hx hnk]; case: (pselect (A x))=> ha; [right|left]; by split.
have hAKf : mu (A `\` K) \is a fin_num.
  rewrite ge0_fin_numE; last exact: measure_nonnegative hm _.
  exact: lt_trans hAK (ltry _).
have hEsmall : (mu E < d%:E)%E.
  apply: le_lt_trans (measure_binary_cover hm hCover) _.
  have h := lte_leD hAKf hVA (ltW hAK).
  by rewrite -EFinD -splitr in h.
have hEf : mu E \is a fin_num.
  rewrite ge0_fin_numE; last exact: measure_nonnegative hm _.
  exact: lt_trans hEsmall (ltry _).
have hEi : Int (ch E) (fine (mu E)).
  rewrite fineK //.
  exact: (@measure_characteristic_integral R X mu hm E (ch E)
    (@CharacteristicFunction.laws R X E) hE).
have [b hb] := radon_compact_summability hm hr hCompact.
have hMv : M v := real_integrand_measurable_scalar_norm hm hb.1.
have hMA : M (ch A).
  exact: (@measurable_normed_characteristic R X mu hm A (ch A)
    (@CharacteristicFunction.laws R X A) hA).1.
have hMf : M f.
  apply: (@total_scalar_continuous_binary_operation R X mu hm v (ch A)
    (fun z => z.1-z.2) _ hMv hMA).
  change (continuous (fun z : R^o * R^o => z.1-z.2)).
  move=> z; apply: cvgB; [exact: cvg_fst|exact: cvg_snd].
have hMP : is_measure_measurable_function mu (real_total_integrand (P f)).
  have hPow := @measurable_norm_positive_power R X R^o (fun z => `|z|)
    (@scalar_absolute_value_norm R) mu hm p (total_scalar_function f) hp0 hMf.
  apply: (@measurable_function_graph_equivalent R X _ mu _ _ _ hPow)=> x z.
  rewrite real_total_integrand_graph.
  split.
  - move=> [w [hw hz]]; change (f x=w) in hw; by rewrite hw.
  by move=> hz; exists (f x).
have hAbs x : `|f x| <= ch E x.
  case: (pselect (E x))=> hx.
  - rewrite (characteristic_on_set (@CharacteristicFunction.laws R X E) hx).
    have [hv0 hv1] := andP (compact_cutoff_range hcut x).
    change (is_true (0 <= v x)) in hv0.
    change (is_true (v x <= 1)) in hv1.
    case: (pselect (A x))=> hAx.
    + rewrite /f (characteristic_on_set (@CharacteristicFunction.laws R X A) hAx).
      rewrite ler_norml; apply/andP; split.
      * by rewrite lerBrDl addrC addNr.
      rewrite lerBlDr; apply: le_trans hv1 _; by rewrite lerDl.
    by rewrite /f (characteristic_off_set (@CharacteristicFunction.laws R X A) hAx)
      subr0 (ger0_norm hv0).
  rewrite (characteristic_off_set (@CharacteristicFunction.laws R X E) hx).
  case: (pselect (K x))=> hKx.
  - have hOn : v x = 1 := compact_cutoff_on_set hcut hKx.
    by rewrite /f hOn
      (characteristic_on_set (@CharacteristicFunction.laws R X A) (hKA x hKx)) subrr normr0.
  have hnV : ~ V x by move=> hh; apply: hx; split.
  have hV0 : v x=0.
    have hS : real_function_support v `<=` V := localized_compact_cutoff_support hv.
    apply: real_function_zero_off_support=> hs; exact: hnV (hS x hs).
  have hnA : ~ A x by move=> ha; exact: hnV (hAV x ha).
  by rewrite /f hV0 (characteristic_off_set (@CharacteristicFunction.laws R X A) hnA) subrr normr0.
have hPowDom x : `|P f x| <= ch E x.
  rewrite ger0_norm ?real_power_nonnegative //.
  apply: le_trans (real_power_monotone (normr_ge0 _) (hAbs x) hp0) _.
  case: (pselect (E x))=> hx.
  - by rewrite (characteristic_on_set (@CharacteristicFunction.laws R X E) hx) real_power_one_base.
  by rewrite (characteristic_off_set (@CharacteristicFunction.laws R X E) hx)
    real_power_zero_base ?gt_eqF.
have [a [ha hab]] := @real_total_dominated_integral R X mu hm _ _ _ hMP hEi hPowDom.
have hAE := @real_total_nonnegative_almost R X mu hm (P f) (fun _ => real_power_nonnegative _ _).
have [hI hI0] := @nonnegative_measurable_function_integral R X mu hm _ hMP hAE.
have ha0 : 0 <= a by move: hI0; rewrite (measure_integral_unique hI ha) lee_fin.
have [hL hEq] := @gt_scalar_lp_of_power R X mu hm p f a hp ha0 hMf ha.
exists v; split=> //; split=> //.
have hSmall : a < d.
  apply: le_lt_trans (le_trans (ler_norm a) hab) _.
  by move: hEsmall; rewrite -[mu E]fineK // lte_fin.
have hInv : 0 < p^-1 by rewrite invr_gt0.
have hNormLt := @real_power_strict_monotone R a d p^-1 ha0 hSmall hInv.
rewrite hEq; by rewrite /d real_power_root_cancel ?ltW // in hNormLt.
Qed.
End CharacteristicApproximation.
