(** Federer (1969), 4.2.26, p. 431. The variation in the region
    of small cubical weights becomes uniformly small along a
    sequence with convergent full weighted integrals. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric ExtendedRealOrderTopology ExtendedRealOrderLimit
  ExtendedRealPartial PartialFunctionUP PartialFunctionBasic
  PartialZeroExtension PartialExtendedArithmetic MeasureUP MeasureAlmostUP
  MeasureAlmostBasic PartialExtendedOrderLoci RadonMeasureUP
  SummableRealFunctionUP RadonCompactScalarIntegral MeasureIntegralUP
  MeasureIntegralBounds MeasureIntegralUniqueness MeasureIntegralDifference
  MeasureSubsetIntegral MeasureUpperIntegralMonotone
  CubicalRetraction CubicalRetractionIntegralWeight
  NuDeformationTranslationIntegral NuDeformationWeightedConvergenceApprox.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuDeformationWeightedConvergenceTail.
Variable R : realType.
Variable n : nat.
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation W := (@nu_deformation_weighted_integral R n).
Local Notation u d := (@cubical_retraction_weight R n d).
Local Notation w d := (@cubical_weight_power R n d).
Local Notation delta k := ((k.+1%:R : R)^-1).
Local Notation total := partial_function_total.
Local Notation realf := real_total_integrand.
Local Notation weight d a := (total (fun x : E => w d (a + x))).

Variables (K : set E) (hK : compact K).
Local Notation test := (@nu_deformation_compact_weight_test R n K hK).

(** Source for [nu_deformation_small_weight_tail_bound]: the
    weighted integral over any set where the compact test
    vanishes is bounded by the difference of the full integral
    and the test integral. Supporting the cutoff limit in
    the deformation modulo nu, Federer 4.2.26, p. 431. *)
Lemma nu_deformation_small_weight_tail_bound (mu : set E -> \bar R)
    (hm : is_measure mu) (hr : is_radon_measure mu) d k a (B : set E) :
  (forall x, B x -> u d (a + x) <= delta k) -> (W mu d a < +oo)%E ->
  (measure_subset_upper_integral mu B (weight d a) <=
    (fine (W mu d a) - radon_compact_integral hm hr (test d k a))%:E)%E.
Proof.
move=> hSmall hF.
have [hKc [hBound hZero]] :=
  @nu_deformation_compact_weight_test_laws R n K hK d k a.
have [hW hW0] := @nu_deformation_weighted_integral_laws R n mu d a hm hr.
have hFnum : W mu d a \is a fin_num by rewrite (ge0_fin_numE hW0).
rewrite -(fineK hFnum) in hW.
have hJ := radon_compact_integral_laws hm hr hKc.
have hDiff := measure_integral_finite_difference hm hW hJ.
have eUpper := measure_upper_integral_unique
  (measure_upper_integral_specification _ _) hDiff.2.1.
rewrite -eUpper /measure_subset_upper_integral.
apply: (@measure_upper_integral_monotone R E mu hm
  (partial_function_zero_extension (0 : extended_real_line R) B (weight d a))
  (partial_extended_function_subtract (weight d a) (realf (test d k a)))).
apply: (measure_almost_everywhere_mono hm _
  (measure_almost_everywhere_true hm)) => x _.
have hGraph : partial_function_graph
    (partial_extended_function_subtract (weight d a) (realf (test d k a))) x
    (w d (a + x) + ((-test d k a x)%R)%:E)%E.
  apply/partial_extended_function_add_graph.
  exists (w d (a + x)), ((-test d k a x)%R)%:E; split=> //; split.
    exists (test d k a x)%:E; split; first exact/real_total_integrand_graph.
    by rewrite EFinN.
  by case: (w d (a + x)); rewrite /extended_add.
case: (pselect (B x))=> hx.
  exists (w d (a + x)), (w d (a + x) + ((-test d k a x)%R)%:E)%E.
  split; first by apply/partial_function_zero_extension_graph; left.
  split; first exact: hGraph.
  by rewrite (hZero x (hSmall x hx)) oppr0 adde0.
exists 0%E, (w d (a + x) + ((-test d k a x)%R)%:E)%E.
split; first by apply/partial_function_zero_extension_graph; right.
split; first exact: hGraph.
by have := leeD (hBound x).2 (lexx ((-test d k a x)%R)%:E);
  rewrite -EFinD addrN.
Qed.

(** Source for [nu_deformation_small_weight_tails_eventually]:
    convergence of the full weighted masses and of compact
    tests supplies uniform eventual control over all subsets of
    a sufficiently small cubical sublevel. This supports the
    cutoff approximation in Federer 4.2.26, p. 431. *)
Theorem nu_deformation_small_weight_tails_eventually
    (rho : nat -> set E -> \bar R) (mu : set E -> \bar R) d a :
  (forall i, is_measure (rho i) /\ is_radon_measure (rho i)) ->
  is_measure mu -> is_radon_measure mu -> measure_almost_everywhere mu K ->
  nu_deformation_compact_measure_limit rho mu -> (W mu d a < +oo)%E ->
  extended_order_limit (fun i => W (rho i) d a) (W mu d a) ->
  forall e : R, 0 < e -> exists delta : R, 0 < delta /\
    exists N, forall i, (N <= i)%N -> forall B : set E,
      (forall x, B x -> u d (a + x) <= delta) ->
      (measure_subset_upper_integral (rho i) B (weight d a) <= e%:E)%E.
Proof.
move=> hR hm hr hCarry hWeak hF hLimit e he.
have [_ hW0] := @nu_deformation_weighted_integral_laws R n mu d a hm hr.
have hWfin : W mu d a \is a fin_num by rewrite (ge0_fin_numE hW0).
pose b := fine (W mu d a).
have eb : W mu d a = b%:E := esym (fineK hWfin).
have he3 : 0 < e / 3 by rewrite divr_gt0 //; lra.
have hLow : ((b - e / 3)%:E < W mu d a)%E by rewrite eb lte_fin; lra.
have hHigh : (W mu d a < (b + e / 3)%:E)%E by rewrite eb lte_fin; lra.
have hInc := @nu_deformation_compact_weight_integrals R n K hK
  mu hm hr d a hCarry hF.
have [k hk] := hInc.2.1 _ hLow.
have hJLow := hk k (leqnn k).
have hKc := (@nu_deformation_compact_weight_test_laws R n K hK d k a).1.
have [v [l [hV [hL hWeakLimit]]]] := hWeak _ hKc.
have eL := measure_integral_unique (radon_compact_integral_laws hm hr hKc) hL.
rewrite eL in hJLow.
have hCut : ((l - e / 3)%:E < l%:E)%E by rewrite lte_fin; lra.
have [N1 hN1] := hWeakLimit.1 _ hCut.
have [N2 hN2] := hLimit.2 _ hHigh.
exists (delta k); split; first by rewrite invr_gt0 ltr0n.
exists (maxn N1 N2)=> i hi B hB.
have hAi := hN1 i (leq_trans (leq_maxl N1 N2) hi).
have hWi := hN2 i (leq_trans (leq_maxr N1 N2) hi).
have [hmI hrI] := hR i.
have hWiF := lt_trans hWi (ltry _).
have hU := @nu_deformation_small_weight_tail_bound (rho i)
  hmI hrI d k a B hB hWiF.
have eV := EFin_inj (measure_integral_unique
  (radon_compact_integral_laws hmI hrI hKc) (hV i)).
rewrite eV in hU; apply: (le_trans hU); rewrite lee_fin.
have [_ hWi0] :=
  @nu_deformation_weighted_integral_laws R n (rho i) d a hmI hrI.
have hWiNum : W (rho i) d a \is a fin_num by rewrite (ge0_fin_numE hWi0).
have eWi : W (rho i) d a = (fine (W (rho i) d a))%:E := esym (fineK hWiNum).
rewrite eWi lte_fin in hWi.
rewrite lte_fin in hAi hJLow.
have hFirst : b < l + e / 3 by rewrite -ltrBlDr.
have hSecond : l < v i + e / 3 by rewrite -ltrBlDr.
have hTogether : b < v i + e / 3 + e / 3.
  apply: lt_trans hFirst _; by rewrite ltrD2r.
have hLast : fine (W (rho i) d a) < v i + e / 3 + e / 3 + e / 3.
  apply: lt_trans hWi _; by rewrite ltrD2r.
have eCancel : v i + e / 3 + e / 3 + e / 3 = v i + (e / 3) * 3 by ring.
have hThree : (3 : R) != 0 by rewrite pnatr_eq0.
rewrite eCancel divfK // in hLast.
rewrite lerBlDr addrC; exact: ltW hLast.
Qed.
End NuDeformationWeightedConvergenceTail.
