(** MK2, Corollary 3.17. Parametrise an actual Lipschitz
    competitor by arclength, using its metric variation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology derive normedtype.
From Federer Require Import RealMetricBackground CurveVariationUP CurveArcLength
  CurveLipschitzFactor LipschitzCurveVariation ArcLengthImageMeasure NormMetricScaleContinuity SegmentAverage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachPathArclength.
Variables (R : realType) (Y : metricType R).
Local Notation U := (real_line_metric R).

Lemma mk2_lipschitz_path_arclength (K : set Y) (f : U -> Y) (C : R) :
  0 <= C -> (forall t, K (f t)) ->
  (forall s t, mdist (f s) (f t) <= C * `|s-t|) ->
  let L := fine (curve_variation f 0 1) in
  0 <= L /\ L <= C /\ exists F : U -> Y,
    F 0=f 0 /\ F 1=f 1 /\ (forall t, K (F t)) /\
    forall s t, mdist (F s) (F t) <= L * `|s-t|.
Proof.
move=> hC hK hLip L.
have hFin := @lipschitz_curve_locally_finite_variation R Y f C hLip.
have hCont : continuous f.
  apply: (@metric_fixed_lipschitz_continuous R U Y f C hC)=> x y.
  by rewrite real_line_metric_distanceE; exact: hLip.
have hArc := @continuous_curve_arc_length_continuous R Y f hFin hCont.
have hS0 := @arc_length_zero R Y f.
have hS1 : arc_length f 1=L by rewrite /arc_length ler01.
have hNonneg : 0 <= L.
  have he := @arc_length_monotone R Y f hFin 0 1 ler01.
  by rewrite hS0 hS1 in he.
have hBound : L <= C.
  have h := @lipschitz_curve_variation_bound R Y f C 0 1 hLip.
  by rewrite -(@fineK R _ (@curve_variation_fin_num R Y f hFin 0 1 ler01))
    lee_fin subr0 mulr1 in h.
pose c (t : U) := segment_clamp t.
pose F (t : U) := @arc_length_factor R Y f (L*c t).
have hRange t : range (arc_length f) (L*c t).
  have h01 : (0 <= L*c t <= L).
    have /andP [ht0 ht1] := segment_clamp_range t.
    apply/andP; split; first exact: mulr_ge0 hNonneg ht0.
    by have h := ler_wpM2l hNonneg ht1; rewrite mulr1 in h.
  have hr : Num.min (arc_length f 0) (arc_length f 1) <= L*c t <=
      Num.max (arc_length f 0) (arc_length f 1).
    by rewrite hS0 hS1 (min_l hNonneg) (max_r hNonneg).
  have hs : {within (`[0,1] : set R^o), continuous (arc_length f : R^o -> R^o)}.
    exact (@continuous_subspaceT [the topologicalType of R^o] [the topologicalType of R^o] `[0,1] _ hArc).
  have [z _ hz] := @IVT R (arc_length f) 0 1 (L*c t) ler01 hs hr.
  by exists z.
have hC0 : c 0=0 by apply: segment_clamp_id; rewrite lexx ler01.
have hC1 : c 1= 1 by apply: segment_clamp_id; rewrite lexx ler01.
have hF0 : F 0=f 0.
  rewrite /F hC0 mulr0.
  by have h := @arc_length_factor_compose R Y f hFin 0; rewrite hS0 in h.
have hF1 : F 1=f 1.
  rewrite /F hC1 mulr1.
  by have h := @arc_length_factor_compose R Y f hFin 1; rewrite hS1 in h.
split=> //; split=> //; exists F; split=> //; split=> //.
split.
- move=> t; rewrite /F; have [z _ <-] := hRange t.
  by rewrite (@arc_length_factor_compose R Y f hFin); exact: hK.
move=> s t.
apply: le_trans (@arc_length_factor_lipschitz R Y f hFin _ _ (hRange s) (hRange t)) _.
have hAbs : `|L*c s-L*c t| = L * `|c s-c t| by rewrite -mulrBr normrM (ger0_norm hNonneg).
rewrite hAbs.
exact (ler_wpM2l hNonneg (@segment_clamp_lipschitz R s t)).
Qed.
End ReachPathArclength.
