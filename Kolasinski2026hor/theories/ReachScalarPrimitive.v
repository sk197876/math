(** MK2, Corollary 3.17. Bounded scalar densities give
    Lipschitz primitives of the components of the momentum.
    On a compact parameter interval the primitive is extended
    constantly from its endpoint values. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import RealNormUP NormMetric RealMetricBackground SegmentAverage LebesgueScalarMeasure
  EuclideanLebesgueBoxes ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic
  PartialZeroExtension PartialZeroExtensionLaws MeasureUP MeasureRestriction MeasureAlmostUP
  MeasureAlmostBasic RestrictedAlmostEverywhere RestrictedFunctionMeasurability
  MeasureIntegralUP MeasureIntegralComparison MeasureIntegralGraphEquivalence MeasureIntegralUniqueness MeasureSubsetIntegral RestrictedIntegralIdentity
  FiniteMeasureEssentialBoundIntegrable FiniteMeasureBoundedNorm
  MeasurableFunctionUP SummableRealFunctionUP TotalScalarLpUP RealSegmentIntegralDifference
  SummablePrimitiveDifferentiation RealCurveDerivativeUP NullSubsetIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachScalarPrimitive.
Variable R : realType.
Local Notation U := (real_line_metric R).
Local Notation mu := (@lebesgue_scalar_measure R).
Local Notation hmu := (@lebesgue_scalar_is_measure R).
Local Notation Interval a b := (`[a,b] : set U).
Local Notation Int f a b z :=
  (is_measure_subset_integral mu (Interval a b) (real_total_integrand f) z%:E).

Lemma mk2_interval_integral_bound (f : U -> R) a b z c C :
  a <= b -> Int f a b z ->
  measure_almost_everywhere_on mu (Interval a b) [set t | c <= f t <= C] ->
  c*(b-a) <= z <= C*(b-a).
Proof.
move=> hab hI hBound.
pose nu := measure_restrict mu (Interval a b).
have hn := measure_restrict_is_measure hmu (Interval a b).
have hMeas := @lebesgue_scalar_segment_measurable R a b.
have hMass : nu setT = (b-a)%:E by rewrite /nu /measure_restrict setIT lebesgue_scalar_segment.
have hIf := (@restricted_integral_zero_extension_iff R U mu hmu _ _ _ hMeas).2 hI.
have hIC := @finite_measure_constant_integral R U nu hn (b-a) C hMass.
have hIc := @finite_measure_constant_integral R U nu hn (b-a) c hMass.
have hB : measure_almost_everywhere nu [set t | c <= f t <= C] := hBound.
apply/andP; split.
- suff h : ((c*(b-a))%:E <= z%:E)%E by move: h; rewrite lee_fin.
  apply: (@measure_integral_monotone R U nu hn _ _ _ _ hIc hIf).
  apply: (measure_almost_everywhere_mono hn _ hB)=> t /andP [ht _].
  exists c%:E,(f t)%:E; split; first by [].
  split; first exact/real_total_integrand_graph.
  by rewrite lee_fin.
- suff h : (z%:E <= (C*(b-a))%:E)%E by move: h; rewrite lee_fin.
  apply: (@measure_integral_monotone R U nu hn _ _ _ _ hIf hIC).
  apply: (measure_almost_everywhere_mono hn _ hB)=> t /andP [_ ht].
  exists (f t)%:E,C%:E; split; first exact/real_total_integrand_graph.
  by split=> //; rewrite lee_fin.
Qed.

Lemma mk2_bounded_scalar_primitive (f : U -> R) (M : R) :
  0 <= M ->
  is_measure_measurable_function mu (total_scalar_function f) ->
  measure_almost_everywhere_on mu (Interval 0 1) [set t | `|f t|<=M] ->
  exists F : U -> R,
    (forall s t, `|F s-F t|<=M*`|s-t|) /\
    (forall t, 0<=t<=1 -> Int f 0 t (F t)) /\
    F 0=0 /\ (forall t, F (segment_clamp t)=F t) /\
    measure_almost_everywhere_on mu (Interval 0 1)
      [set t | has_real_curve_derivative F t (f t)].
Proof.
move=> hM hMeas hBound.
have hI a b (hab : a <= b) (ha : 0 <= a) (hb : b <= 1) :
    exists z, Int f a b z.
  pose nu := measure_restrict mu (Interval a b).
  have hn := measure_restrict_is_measure hmu (Interval a b).
  have hA := @lebesgue_scalar_segment_measurable R a b.
  have hFin : (nu setT < +oo)%E.
    by rewrite /nu /measure_restrict setIT (lebesgue_scalar_segment hab); exact: ltry.
  have hMeas' : is_measure_measurable_function nu (total_scalar_function f).
    apply: (@measurable_function_for_restricted_measure R U
      [the topologicalType of real_norm_metric_space (@scalar_absolute_value_norm R)]
      mu hmu (Interval a b)); exact: hMeas.
  have hSub : Interval a b `<=` Interval 0 1.
    move=> t; rewrite /= !in_itv /= => /andP [htA htB].
    by rewrite (le_trans ha htA) (le_trans htB hb).
  have hB : measure_almost_everywhere nu [set t | `|f t|<=M].
    apply: (@measure_null_subset R U mu hmu _ _ _ hBound)=> t [hRt hNt].
    exact (conj (hSub t hRt) hNt).
  have [z hz] := @finite_measure_essentially_bounded_summable R U nu f M hn
    hFin hM hMeas' hB.
  exists z; exact: ((@restricted_integral_zero_extension_iff R U mu hmu _ _ _ hA).1 hz).
have hExists t : exists z, 0<=t<=1 -> Int f 0 t z.
  case: (pselect (0<=t<=1))=> [/andP [ht0 ht1]|ht].
  - have [z hz] := hI 0 t ht0 (lexx _) ht1.
    by exists z.
  - by exists 0=> h; exfalso; apply: ht.
have [F0 hF0] := choice hExists.
pose F (t : U) := F0 (segment_clamp t).
have hF t (ht : 0<=t<=1) : Int f 0 t (F t).
  by rewrite /F (segment_clamp_id ht); exact: hF0.
have hStep u v (hu : 0<=u) (huv : u<=v) (hv : v<=1) :
    Int f u v (F v-F u).
  apply: (@lebesgue_segment_integral_finite_difference R (real_total_integrand f) 0 u v (F u) (F v) hu huv).
  - apply: hF; by rewrite hu (le_trans huv hv).
  - apply: hF; by rewrite (le_trans hu huv) hv.
have hLoc u v (hu : 0<=u) (huv : u<=v) (hv : v<=1) : `|F v-F u|<=M*(v-u).
  have hB : measure_almost_everywhere_on mu (Interval u v) [set t | -M <= f t <= M].
    apply: (@measure_null_subset R U mu hmu _ _ _ hBound)=> t [ht hn].
    split.
    + move: ht; rewrite /= !in_itv /= => /andP [htu htv].
      by rewrite (le_trans hu htu) (le_trans htv hv).
    + move=> h.
      have hAbs : `|f t|<=M := h.
      apply: hn.
      by move: hAbs; rewrite ler_norml.
  have /andP [hLo hHi] := mk2_interval_integral_bound huv (hStep u v hu huv hv) hB.
  by rewrite ler_norml -mulNr hLo hHi.
have hLip s t : `|F s-F t|<=M*`|s-t|.
  pose u := segment_clamp s; pose v := segment_clamp t.
  have /andP [hu0 hu1] : 0 <= u <= 1 := segment_clamp_range s.
  have /andP [hv0 hv1] : 0 <= v <= 1 := segment_clamp_range t.
  have hC := segment_clamp_lipschitz s t.
  change (`|F0 u-F0 v|<=M*`|s-t|).
  have hU : F u=F0 u by rewrite /F segment_clamp_id // hu0 hu1.
  have hV : F v=F0 v by rewrite /F segment_clamp_id // hv0 hv1.
  rewrite -hU -hV; apply: le_trans _ (ler_wpM2l hM hC).
  case: (leP u v)=> huv.
  - have hnuv : 0<=v-u by rewrite subr_ge0.
    by rewrite [`|F u-F v|]distrC [`|u-v|]distrC (ger0_norm hnuv);
      exact: hLoc u v hu0 huv hv1.
  - have hnuv : 0<=u-v by rewrite subr_ge0; exact: ltW huv.
    by rewrite (ger0_norm hnuv); exact: hLoc v u hv0 (ltW huv) hu1.
have hOne : 0<= (1:R) <=1 by rewrite ler01 lexx.
have hSum : is_measure_summable mu (partial_function_zero_extension (0:extended_real_line R)
    (Interval 0 1) (real_total_integrand f)).
  by exists (F 1); exact: hF _ hOne.
have hPrefix t (ht0 : 0<=t) (ht1 : t<=1) :
    is_measure_subset_integral mu (Interval 0 t)
      (partial_function_zero_extension (0:extended_real_line R)
        (Interval 0 1) (real_total_integrand f)) (F t)%:E.
  have hFt : Int f 0 t (F t) by apply: hF; rewrite ht0 ht1.
  apply: (measure_integral_graph_equivalent _ hFt)=> y z.
  case: (pselect (Interval 0 t y))=> hy.
  - have hY : Interval 0 1 y.
      move: hy; rewrite /= !in_itv /= => /andP [hy0 hyt].
      by rewrite hy0 (le_trans hyt ht1).
    by rewrite !partial_function_zero_extension_on.
  - by rewrite !partial_function_zero_extension_off.
have hAE := summable_primitive_derivative_almost_everywhere hSum hPrefix.
exists F; split=> //; split=> //; split.
- have ht0 : 0<= (0:R) <=1 by rewrite lexx ler01.
  have h0 := hF 0 ht0.
  have hN : mu (Interval 0 0) = 0%E by rewrite lebesgue_scalar_segment ?lexx ?subrr.
  have hz := @null_target_subset_integral R U mu (real_total_integrand f)
    (Interval 0 0) hmu hN.
  exact: EFin_inj (measure_integral_unique h0 hz).
- split; first by move=> t; rewrite /F (segment_clamp_id (segment_clamp_range t)).
  apply/(measure_almost_everywhere_on_implication _ _ _).
  have hAE' := (measure_almost_everywhere_on_implication _ _ _).1 hAE.
  apply: (measure_almost_everywhere_mono hmu _ hAE')=> t ht htB.
  have [a [ha hFa]] := ht htB.
  have hVal : (f t)%:E=a%:E.
    by move: hFa; rewrite partial_function_zero_extension_on // real_total_integrand_graph.
  change (has_real_curve_derivative F t (f t)); by rewrite (EFin_inj hVal).
Qed.
End ReachScalarPrimitive.
