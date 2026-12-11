(** Federer (1969), 5.2.4, p. 538, the square integral on a
    contracted ball that appears in the remainder estimate. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm AffineDilation EuclideanLebesgueDimensions
  ExtendedRealOrderTopology MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral
  MeasureIntegralGraphEquivalence MeasureIntegralComparison MeasurableGraphEquivalence
  RestrictedIntegralIdentity NonnegativeSubsetIntegralComparison
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension PartialFunctionPrecomposition
  PartialExtendedOrderLoci SummableRealFunctionUP MeasurableFunctionUP
  SobolevBallDilation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DilatedSquareIntegral.
Variable R : realType.
Variable m : nat.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation normX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation L := (@euclidean_lebesgue_measure R m).
Variables (b : X) (r s : R).
Local Notation A := [set x : X | normX (x-b) < r].
Local Notation B := [set x : X | normX (x-b) < s*r].

(** Source for [sobolev_dilated_nonnegative_integral_bound]: the
    volume change in the penultimate estimate of Federer 5.2.4,
    p. 538. In the application (g) is the squared Hilbert norm
    of the top differential. Restriction to the smaller ball can
    only decrease its integral. *)
Lemma sobolev_dilated_nonnegative_integral_bound (g : X -> R) (a : R) :
  0 < r -> 0 < s <= 1 ->
  measure_measurable L A -> measure_measurable L B ->
  is_measure_measurable_function L (real_total_integrand g) ->
  (forall x, 0 <= g x) ->
  is_measure_subset_integral L A (real_total_integrand g) a%:E ->
  exists c : R, is_measure_integral (measure_restrict L A)
    (real_total_integrand (fun x => g (@affine_dilation R (R_n R m) b s x))) c%:E /\
    0 <= c <= (s^+m)^-1*a.
Proof.
move=> hr /andP [hs hs1] hA hB hMeas hg hi.
have hL := euclidean_lebesgue_is_measure R m.
have hCut := @nonnegative_total_subset_integral_exists R X L hL B
  (fun x => ((g x)%:E : extended_real_line R)) hB _ _.
have hf : is_measure_measurable_function L
  (partial_function_total (fun x : X => ((g x)%:E : extended_real_line R))).
  apply: (measurable_function_graph_equivalent _ hMeas)=>x z.
  by rewrite real_total_integrand_graph.
have hSign x : (0 <= (g x)%:E)%E by rewrite lee_fin.
have [v [hv hv0]] := hCut hf hSign.
have hv' : is_measure_subset_integral L B (real_total_integrand g) v.
  apply: (measure_integral_graph_equivalent _ hv)=>x z.
  by rewrite !partial_function_zero_extension_graph real_total_integrand_graph.
have hBA : B `<=` A.
  have hScale : s*r <= r.
    have h := ler_wpM2r (ltW hr) hs1; by rewrite mul1r in h.
  by move=> x hx; exact: lt_le_trans hx hScale.
have hLe : (v <= a%:E)%E.
  apply: (@measure_integral_monotone R X L hL _ _ _ _ hv' hi).
  apply: (@measure_almost_everywhere_mono R X L hL setT _ _
    (measure_almost_everywhere_true hL))=> x _.
  case: (pselect (B x))=> hx.
  - exists (g x)%:E,(g x)%:E.
    by rewrite !(partial_function_zero_extension_on _ _ _ hx)
      !(partial_function_zero_extension_on _ _ _ (hBA x hx))
      real_total_integrand_graph lexx; split=> //; split.
  - exists 0%E,(if pselect (A x) then (g x)%:E else 0%E).
    rewrite (partial_function_zero_extension_off _ _ _ hx); split=> //.
    case: (pselect (A x))=>hAx.
    * rewrite (partial_function_zero_extension_on _ _ _ hAx)
        real_total_integrand_graph lee_fin; split=> //; exact: hg.
    * by rewrite (partial_function_zero_extension_off _ _ _ hAx); split.
have hFin : v \is a fin_num.
  by rewrite (ge0_fin_numE hv0); exact: le_lt_trans hLe (ltry _).
pose d := fine v.
have hd : v = d%:E by rewrite /d fineK.
rewrite hd in hv' hv0 hLe.
have hPull := @sobolev_ball_dilation_integral R m b r s (real_total_integrand g) d%:E hs hv'.
rewrite -EFinM in hPull.
exists ((s^+m)^-1*d); split.
- apply: (restricted_integral_zero_extension_iff hL _ _ hA).2.
  apply: (measure_integral_graph_equivalent _ hPull)=>x z.
  rewrite !partial_function_zero_extension_graph.
  change (((A x /\ partial_function_graph (real_total_integrand g)
    (@affine_dilation R (R_n R m) b s x) z) \/ (~ A x /\ z = 0%E)) <->
    ((A x /\ partial_function_graph (real_total_integrand
      (fun y => g (@affine_dilation R (R_n R m) b s y))) x z) \/
      (~ A x /\ z = 0%E))).
  by rewrite !real_total_integrand_graph.
- rewrite lee_fin in hv0.
  rewrite lee_fin in hLe.
  have hMul : 0 <= (s^+m)^-1 by rewrite invr_ge0 exprn_ge0 ?ltW.
  have h0 := mulr_ge0 hMul hv0.
  have hBound := ler_wpM2l hMul hLe.
  apply/andP; split.
  + exact h0.
  + exact hBound.
Qed.
End DilatedSquareIntegral.
