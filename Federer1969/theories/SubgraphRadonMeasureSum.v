(** Federer (1969), 4.5.9, p. 488. The base measure given by the sum of
    Lebesgue measure and the variation of the boundary is Radon. Its
    compact positive integrals are the sums of the component integrals. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets
  reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureBinaryAddition
  RadonMeasureUP RadonMeasureBounds ProperPushforwardOuterBound
  ExtendedRealBounds CurveVariationUP FunctionLatticeUP
  CompactSupportFunctionUP RadonCompactScalarIntegral VariationMeasureIntegral
  MeasureIntegralUniqueness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section RadonMeasureBinaryAddition.
Variable R : realType.
Variable X : topologicalType.
Variables mu nu : set X -> \bar R.
Hypotheses (hm : is_measure mu) (hn : is_measure nu).
Hypotheses (hr : is_radon_measure mu) (hs : is_radon_measure nu).
Local Notation rho := (fun A : set X => mu A + nu A).

(** Source for [radon_measure_binary_addition]: the sum of Lebesgue
    measure and boundary variation used in Federer 4.5.9, p. 488,
    is Radon by 2.2.5, pp. 62–63. Compact approximants are united
    and open approximants intersected, including infinite values. *)
Lemma radon_measure_binary_addition : is_radon_measure rho.
Proof.
constructor.
- exact: radon_hausdorff hr.
- exact: radon_locally_compact hr.
- move=> K hK; exact: lte_add_pinfty (radon_compact_finite hr hK)
    (radon_compact_finite hs hK).
- move=> V hV; exact: measure_binary_addition_measurable
    (radon_open_measurable hr hV) (radon_open_measurable hs hV).
- move=> V hV c hc.
  pose values (q : set X -> \bar R) :=
    [set t | exists K : set X, compact K /\ K `<=` V /\ t = q K].
  have hNonempty q : exists t, values q t.
    exists (q set0), set0; split; first exact: compact0.
    by split; first exact: sub0set.
  have hFinite q (hqm : is_measure q) (hqr : is_radon_measure q) t :
      values q t -> exists a : R, t = a%:E.
    move=> [K [hK [_ ->]]].
    exists (fine (q K)); symmetry; apply: fineK.
    by rewrite (ge0_fin_numE (measure_nonnegative hqm K))
      (radon_compact_finite hqr hK).
  rewrite /= (radon_inner_formula hm hr hV) (radon_inner_formula hn hs hV).
  apply: (@extended_sup_sum_bound R (values mu) (values nu) c
    (hNonempty mu) (hNonempty nu) (hFinite mu hm hr) (hFinite nu hn hs)).
  move=> a b [K [hK [hKV ->]]] [L [hL [hLV ->]]].
  have hUV : K `|` L `<=` V by move=> x [hx|hx]; [exact: hKV|exact: hLV].
  apply: le_trans (hc _ (compactU hK hL) hUV).
  exact: leeD (measure_mono hm (@subsetUl X K L))
    (measure_mono hn (@subsetUr X K L)).
- move=> A c hc; apply/lee_addgt0Pr=> eps heps.
  have hHalf : (0 < eps / 2)%R by rewrite divr_gt0 // ltr0n.
  have [V [hV [hAV hMu]]] := radon_open_outer_error_bound hm hr A hHalf.
  have [W [hW [hAW hNu]]] := radon_open_outer_error_bound hn hs A hHalf.
  have hAI : A `<=` V `&` W by move=> x hx; split; [exact: hAV|exact: hAW].
  apply: le_trans (hc _ (openI hV hW) hAI) _.
  apply: le_trans (leeD (measure_mono hm (@subIsetl X V W))
    (measure_mono hn (@subIsetr X V W))) _.
  apply: le_trans (leeD hMu hNu) _.
  by rewrite addeACA -EFinD -splitr addeC.
Qed.

(** Source for [radon_positive_compact_integral_binary_addition]:
    the positive compact test for the sum of base measures in Federer
    4.5.9, p. 488, integrates as the sum of its tests for the two
    components, by the characteristic expansion in 2.5.6, p. 98. *)
Lemma radon_positive_compact_integral_binary_addition
    (hMeasure : is_measure rho) (hRadon : is_radon_measure rho) (f : X -> R) :
  positive_function_lattice (@compactly_supported_continuous_functions R X) f ->
  @radon_positive_compact_integral R X rho hMeasure hRadon f =
    (@radon_positive_compact_integral R X mu hm hr f +
     @radon_positive_compact_integral R X nu hn hs f)%R.
Proof.
move=> hf.
have hFI := @radon_positive_compact_integral_laws R X rho hMeasure hRadon f hf.
have hMu := @radon_positive_compact_integral_laws R X mu hm hr f hf.
have hNu := @radon_positive_compact_integral_laws R X nu hn hs f hf.
have hSum := @variation_measure_real_integral R X mu nu hm hn f _ _
  hf.2 hMu hNu.
exact: EFin_inj (measure_integral_unique hFI hSum).
Qed.

End RadonMeasureBinaryAddition.
