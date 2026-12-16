(** MK2, Corollary 3.17. A two-sided energy minimum is
    stationary. Difference quotients are needed only near
    the chosen path, where the variation stays in the chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import RealCurveDerivativeUP TangentConeBasic DominatedParametricPartial
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralUniqueness
  PartialExtendedOrderLoci PartialAbsolutePartsGraph PartialDominatedConvergence
  MeasureBoundedConvergence SummableRealFunctionUP SummableRealArithmetic
  ExtendedRealOrderLimit RealErrorOrderLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Local Lemma scalar_derivative_at_local_minimum (R : realType) (J : R -> R) b r :
  0 < r -> (forall s, `|s| < r -> J 0 <= J s) ->
  has_real_curve_derivative J 0 b -> b=0.
Proof.
move=> hr hMin hDer.
apply/eqP; rewrite eq_le; apply/andP; split.
- rewrite leNgt; apply/negP=> hb.
  have he : 0 < b/2 by rewrite divr_gt0 ?ltr0n.
  have [d [hd hDiff]] := hDer _ he.
  pose s := Num.min r d / 2.
  have hs0 : 0 < s by rewrite /s divr_gt0 ?lt_min ?hr ?hd ?ltr0n.
  have hs : s < Num.min r d.
    by rewrite /s ltr_pdivrMr ?ltr0n // ltr_pMr ?lt_min ?hr ?hd ?ltr1n.
  have /andP [hsr hsd] : (s<r) && (s<d) by move: hs; rewrite lt_min.
  have hNorm : `|-s|=s by rewrite normrN ger0_norm ?(ltW hs0).
  have hNear : 0 < `|-s| < d by rewrite hNorm hs0 hsd.
  have h := hDiff (-s) hNear.
  rewrite add0r in h.
  have hQ : (J (-s)-J 0)/(-s) <= 0.
    by rewrite mulr_ge0_le0 ?invr_le0 ?oppr_le0 ?(ltW hs0) ?subr_ge0 //; apply: hMin; rewrite hNorm.
  move: h; rewrite ltr_norml=> /andP [h _].
  lra.
- rewrite leNgt; apply/negP=> hb.
  have he : 0 < -b/2 by rewrite divr_gt0 ?oppr_gt0 ?ltr0n.
  have [d [hd hDiff]] := hDer _ he.
  pose s := Num.min r d / 2.
  have hs0 : 0 < s by rewrite /s divr_gt0 ?lt_min ?hr ?hd ?ltr0n.
  have hs : s < Num.min r d.
    by rewrite /s ltr_pdivrMr ?ltr0n // ltr_pMr ?lt_min ?hr ?hd ?ltr1n.
  have /andP [hsr hsd] : (s<r) && (s<d) by move: hs; rewrite lt_min.
  have hNorm : `|s|=s := ger0_norm (ltW hs0).
  have hNear : 0 < `|s| < d by rewrite hNorm hs0 hsd.
  have h := hDiff s hNear.
  rewrite add0r in h.
  have hQ : 0 <= (J s-J 0)/s.
    by rewrite mulr_ge0 ?invr_ge0 ?(ltW hs0) ?subr_ge0 //; apply: hMin; rewrite hNorm.
  move: h; rewrite ltr_norml=> /andP [_ h].
  lra.
Qed.

Section ReachStationaryIntegral.
Variables (R : realType) (T : choiceType) (mu : set T -> \bar R).
Hypothesis hmu : is_measure mu.
Local Notation Integral f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Lemma mk2_stationary_integral (P : R -> T -> R) (J : R -> R)
    (D H : T -> R) b r :
  0 < r ->
  (forall s, `|s| < r -> J 0 <= J s /\ Integral (P s) (J s)) ->
  Integral D b -> is_measure_summable mu (real_total_integrand H) ->
  measure_almost_everywhere mu [set t |
    has_real_curve_derivative (fun s=>P s t) 0 (D t) /\
    forall s, 0 < `|s| < r -> `|(P s t-P 0 t)/s| <= H t] ->
  b=0.
Proof.
move=> hr hJ hD hH hAE.
apply: (@scalar_derivative_at_local_minimum R J b r hr (fun s hs=>(hJ s hs).1)).
move=> e he; apply: contrapT=> hNot.
have hSeq k : exists s : R, (0 < `|s| < Num.min r k.+1%:R^-1) /\
    e <= `|(J s-J 0)/s-b|.
  apply: contrapT=> hNone; apply: hNot.
  exists (Num.min r k.+1%:R^-1); split; first by rewrite lt_min hr invr_gt0 ltr0n.
  move=> s hs; rewrite add0r ltNge; apply/negP=> hBad; apply: hNone.
  by exists s.
have [s hS] := choice hSeq.
have h0 k : 0 < `|s k| := (andP (hS k).1).1.
have hPair k : (`|s k| < r) && (`|s k| < k.+1%:R^-1).
  by move: (andP (hS k).1).2; rewrite lt_min.
have hR k := (andP (hPair k)).1.
have hSmall k := (andP (hPair k)).2.
pose Q k t := (P (s k) t-P 0 t)/s k.
have hZero : `|0 : R| < r by rewrite normr0.
have hJ0 := (hJ _ hZero).2.
have hQ k : Integral (Q k) ((J (s k)-J 0)/s k).
  have hEq : Q k = (fun t=>(s k)^-1*(P (s k) t-P 0 t)).
    by apply: funext=> t; rewrite /Q mulrC.
  rewrite hEq [((J (s k)-J 0)/s k)%R]mulrC.
  have h := real_total_integral_subtract hmu (hJ _ (hR k)).2 hJ0.
  exact (real_total_integral_scale hmu (s k)^-1 h).
have hDom k : measure_almost_everywhere mu (partial_extended_le_locus
    (partial_extended_function_absolute_value (real_total_integrand (Q k)))
    (real_total_integrand H)).
  apply: (measure_almost_everywhere_mono hmu _ hAE)=> t [_ ht].
  exists (`|Q k t|)%:E,(H t)%:E; split.
  - exists (Q k t)%:E; split; first exact/real_total_integrand_graph.
    by rewrite abse_EFin.
  split; first exact/real_total_integrand_graph.
  by rewrite lee_fin; apply: ht; rewrite h0 hR.
have hConv : measure_almost_everywhere mu (partial_extended_convergence_locus
    (fun k=>real_total_integrand (Q k)) (real_total_integrand D)).
  apply: (measure_almost_everywhere_mono hmu _ hAE)=> t [hPt _].
  exists (fun k=>(Q k t)%:E),(D t)%:E; split.
  - by move=> k; exact/real_total_integrand_graph.
  split; first exact/real_total_integrand_graph.
  apply: real_error_extended_order_limit=> c hc.
  have [delta [hd hδ]] := hPt _ hc.
  have [N hN] := shrinking_sequence_bound hSmall hd.
  exists N=> k hk; rewrite /Q.
  have hs : 0 < `|s k| < delta by rewrite (h0 k) (hN k hk).
  by move: (hδ (s k) hs); rewrite add0r.
have [u [v [z [hu [hz [_ [_ hLim]]]]]]] := measure_bounded_convergence hmu
  hH (fun k=>(hQ k).1) hD.1 hDom hConv.
have hzEq : z=b := EFin_inj (measure_integral_unique hz hD).
have huEq k : u k=(J (s k)-J 0)/s k := EFin_inj (measure_integral_unique (hu k) (hQ k)).
rewrite hzEq in hLim.
have [N hN] := extended_finite_order_limit_error hLim he.
by move: (hN N (leqnn N)); rewrite huEq ltNge (hS N).2.
Qed.
End ReachStationaryIntegral.
