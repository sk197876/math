(** Giusti (2003), section 10.4, p. 370. Under the bi-Lipschitz
    change of domain for Theorem 2.14, the pulled-back moments
    are bounded using Federer's Lebesgue and Hausdorff comparison.
    The original Lebesgue measurable functions and null sets are
    retained. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions EuclideanHausdorffLebesgue HausdorffLipschitzImages
  LipschitzUP LipschitzBasic NormMetricScaleContinuity CoveringFamilyUP EuclideanMeasurableBorelCore
  ContinuousBorelPreimages BorelRegularMeasureUP TopologicalBorel
  ExtendedRealOrderTopology MeasureUP MeasureBasic MeasureFiniteClosure MeasureRestriction MeasureScaleIntegral
  MeasureAlmostUP MeasurePushforward PushforwardMeasurableSets MeasurableFunctionUP MeasurableTotalBasic
  PartialFunctionBasic PartialFunctionUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  FiniteMeasurableDomination RadonWeightedPushforwardIntegral SummableRealFunctionUP
  SummableCountableMeasurability CountablyMeasurableUP CountablyMeasurableFunctions.

Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StampacchiaLipschitzMeasure.
Variables (R : realType) (m : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Variables (F G : E -> E) (L K : R).
Hypotheses (hFG : cancel F G) (hGF : cancel G F)
  (hF : is_metric_lipschitz_bound setT F L) (hG : is_metric_lipschitz_bound setT G K).

Lemma giusti_10_63_lipschitz_preimage_measure_bound B :
  (Leb (F @^-1` B) <= (K^+m)%:E*Leb B)%E.
Proof.
have e : F @^-1` B = G @` B.
  apply/seteqP; split=> x.
  - move=> hx; exists (F x)=> //; exact: esym (hFG x).
  by move=> [y hy <-]; change (B (F (G y))); rewrite hGF.
have h := @hausdorff_lipschitz_image_bound R E E G K m hG B.
by rewrite e -(euclidean_hausdorff_spherical_lebesgue (G @` B)).1
  -(euclidean_hausdorff_spherical_lebesgue B).1.
Qed.

Lemma giusti_10_63_lipschitz_preimage_measurable B :
  measure_measurable Leb B -> measure_measurable Leb (F @^-1` B).
Proof.
move=> hB.
have hFC : continuous F.
  apply: (@metric_fixed_lipschitz_continuous R E E F L hF.1).
  by move=> x y; exact: (hF.2 x y Logic.I Logic.I).
have [C [hC [hCB hZero]]] := @euclidean_measurable_borel_core R m B hB.
have hPreH := @giusti_10_63_lipschitz_preimage_measure_bound (B `\` C).
rewrite hZero mule0 in hPreH.
have hNull : Leb (F @^-1` (B `\` C)) = 0%E.
  apply/eqP; rewrite eq_le; apply/andP; split; first exact hPreH.
  exact: (@measure_nonnegative R E Leb hm (F @^-1` (B `\` C))).
have e : B = C `|` (B `\` C).
  apply/seteqP; split=> x hx.
  - case: (pselect (C x))=> h; first by left.
    by right.
  by case: hx=> [hx|[hx _]]; [exact: hCB _ hx|].
rewrite e preimage_setU.
apply: (@measure_measurable_union R E Leb hm).
- apply: (@borel_regular_borel_measurable R E Leb hm (@euclidean_lebesgue_borel_regular R m)).
  exact: (@continuous_borel_preimage E E F hFC C hC).
exact: (@measure_null_measurable R E Leb hm (F @^-1` (B `\` C)) hNull).
Qed.

Theorem giusti_10_63_bilipschitz_pullback_moment C (q : E -> R) s :
  0 < K -> (forall x, 0 <= q x) ->
  is_measure_integral Leb (real_total_integrand q) s%:E ->
  exists t, is_measure_integral (measure_restrict Leb C)
    (real_total_integrand (fun x => q (F x))) t%:E /\ 0 <= t <= K^+m*s.
Proof.
move=> hK hPos hI.
pose c := K^+m.
have hc : 0 < c := exprn_gt0 m hK.
pose nu := measure_restrict Leb C.
have hnu := measure_restrict_is_measure hm C.
pose rho := measure_pushforward F nu.
have hrho := measure_pushforward_is_measure F hnu.
pose lam := measure_scale c Leb.
have hlam := measure_scale_is_measure hm hc.
have hB B : measure_measurable Leb B -> measure_measurable rho B.
  move=> hB; apply: pushforward_measurable_from_preimage.
  apply: measure_restrict_measurable.
  exact: giusti_10_63_lipschitz_preimage_measurable hB.
have hDom B : (rho B <= lam B)%E.
  apply: le_trans _ (giusti_10_63_lipschitz_preimage_measure_bound B).
  apply: (@measure_mono R E Leb hm (C `&` (F @^-1` B)) (F @^-1` B)).
  by move=> x [].
have hReverse : measure_scale c^-1 lam = Leb := measure_scale_inverse Leb hc.
have hTransfer B : measure_measurable lam B -> (lam B < +oo)%E -> measure_measurable rho B.
  move=> hM _.
  have hMeas := @measure_scale_measurable R E lam hlam (c^-1) B hM.
  rewrite hReverse in hMeas.
  exact: (@hB B hMeas).
have hQ0 x z : partial_function_graph (real_total_integrand q) x z -> (0 <= z)%E.
  rewrite real_total_integrand_graph=> <-.
  by rewrite lee_fin; exact: hPos.
have hScale := @measure_scale_integral R E Leb hm c hc _ s%:E hI.
rewrite -EFinM in hScale.
have hCount := (@nonnegative_summable_countably_measurable R E lam hlam _ (c*s) hScale hQ0).
have hCount0 : measure_countably_measurable lam [set x : E | (q x)%:E <> 0%E].
  have e0 : [set x : E | (q x)%:E <> 0%E] =
    partial_function_nonzero_locus 0%E (real_total_integrand q).
    apply/seteqP; split=> x.
    - move=> hx; exists (q x)%:E; by rewrite real_total_integrand_graph.
    move=> [z [hz h0]].
    change ((q x)%:E <> 0%E).
    by rewrite real_total_integrand_graph in hz; rewrite hz.
  by rewrite e0; exact: countably_measurable_function_locus hCount.
have hScale0 : is_measure_integral lam (partial_function_total
    (fun x : E => ((q x)%:E : extended_real_line R))) (c*s)%:E.
  by apply: (measure_integral_graph_equivalent _ hScale)=> x z; rewrite real_total_integrand_graph.
have [v [hv [hv0 hvB]]] := @finite_dominated_nonnegative_integral R E lam rho hlam hrho
  (fun x => (q x)%:E) (c*s)%:E hDom hTransfer
  (fun x => ltac:(by rewrite lee_fin)) hCount0 hScale0.
have hFin : (v < +oo)%E := le_lt_trans hvB (ltry _).
have [t ht] : exists t : R, v=t%:E.
  by case: v hv hv0 hvB hFin=> [v| |] //=; first exists v.
rewrite ht in hv.
rewrite ht !lee_fin in hv0 hvB.
have hM : is_measure_measurable_function nu (real_total_integrand (fun x => q (F x))).
  constructor.
  - have hDomain : partial_function_domain (real_total_integrand (fun x : E => q (F x))) = setT.
      apply/seteqP; split=> x _; first exact Logic.I.
      by exists (q (F x))%:E; rewrite real_total_integrand_graph.
    by rewrite /measure_almost_everywhere hDomain setCT measure_empty.
  move=> U hU.
  have e0 : partial_function_preimage (real_total_integrand (fun x : E => q (F x))) U =
      F @^-1` (partial_function_preimage (real_total_integrand q) U).
    apply/seteqP; split=> x.
    - move=> [z [hz hZ]].
      change (partial_function_preimage (real_total_integrand q) U (F x)).
      exists z; split; last exact hZ.
      exact: ((@real_total_integrand_graph R E q (F x) z).2
        ((@real_total_integrand_graph R E (fun y => q (F y)) x z).1 hz)).
    move=> h.
    change (partial_function_preimage (real_total_integrand q) U (F x)) in h.
    move: h=> [z [hz hZ]].
    exists z; split; last exact hZ.
    exact: ((@real_total_integrand_graph R E (fun y => q (F y)) x z).2
      ((@real_total_integrand_graph R E q (F x) z).1 hz)).
  rewrite e0; apply: measure_restrict_measurable; apply: giusti_10_63_lipschitz_preimage_measurable.
  exact: (measurable_function_open_preimage hI.1 hU).
have hV : is_measure_integral rho (real_total_integrand q) t%:E.
  apply: (measure_integral_graph_equivalent _ hv); first by move=> x z; rewrite real_total_integrand_graph.
exists t; split; last by rewrite hv0 hvB.
exact: ((@real_total_pushforward_integral_iff R E E nu hnu F q hM t%:E).2 hV).
Qed.
End StampacchiaLipschitzMeasure.
