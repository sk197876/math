(** Menne (2013), Lemma 3.6, p. 726. Integrate the smooth
    segment estimate over the spatial domain. Translation
    preserves the restricted Lebesgue integral and every
    intermediate translate lies in the original domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions Hom InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness
  InnerConvex NormClassOneUP RealMetricBackground LebesgueScalarMeasure EuclideanLebesgueBoxes
  MeasureUP MeasureRestriction MeasurableFunctionUP ExtendedRealOrderTopology MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  FiniteMeasureBoundedNorm ProductMeasure CountablyMeasurableUP
  MeasureIntegralComparison MeasureAbsoluteSummability PartialExtendedOrderLoci PartialAbsolutePartsGraph
  SummableRealFunctionUP RadialHolderExtensionPolar SobolevTaylorFubini.
From Giusti2003 Require Import BoundaryTranslationPatch BoundaryScalarMeasurePullback.
From Menne2013 Require Import InteriorLoneRestriction.
From Menne2013 Require Import SmoothDifferenceQuotientSegment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmoothDifferenceQuotientLone.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation RT := (real_line_metric R).
Local Notation J := [set t : RT | t \in `[0,1]].
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation nu := (measure_restrict L1 J).
Local Notation hn := (measure_restrict_is_measure (@lebesgue_scalar_is_measure R) J).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable W U : set T.
Hypotheses (hW : measure_measurable Leb W) (hU : is_inner_convex U).
Local Notation mu Q := (measure_restrict Leb Q).
Local Notation hm Q := (measure_restrict_is_measure hLeb Q).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).

Theorem menne_3_6_smooth_quotient_lone_bound (u : X -> Y) (F : X -> H) (z : X) h a :
  0 < h -> NX z <= h -> nu setT = (1:R)%:E ->
  is_norm_class_one_field NX NY U u F ->
  (forall t : RT, J t -> forall x, W x -> U (x+t*:z)) ->
  I (mu U) (fun x => NH (F x)) a ->
  (forall x, W x -> exists j, I nu (fun t => NH (F (x+t*:z))) j) ->
  @is_countably_measure_measurable_function R (T*RT)%type (extended_real_line R)
    (product_measure (hm W) hn) 0%E
    (real_total_integrand (fun p : T*RT => NH (F (p.1+p.2*:z)))) ->
  is_measure_measurable_function (mu W) (real_total_integrand (fun x => NY (h^-1*:(u (x+z)-u x)))) ->
  exists c, I (mu W) (fun x => NY (h^-1*:(u (x+z)-u x))) c /\ c <= a.
Proof.
move=> hh hz hVol hu hPath ha hSec hProd hMeas.
pose G (p : T*RT) := NH (F (p.1+p.2*:z)).
pose Len x := NY (h^-1*:(u (x+z)-u x)).
have hSec0 x : exists j, W x -> I nu (fun t => G (x,t)) j.
  case: (pselect (W x))=> hx; last by exists 0=> hy; exact: False_rect _ (hx hy).
  have [j hj] := hSec x hx; by exists j.
have [avg hAvg] := @boolp.choice T R _ hSec0.
have hVert : measure_almost_everywhere (mu W) [set x | I nu (fun t => G (x,t)) (avg x)].
  apply: (@measure_almost_everywhere_mono R T (mu W) (hm W) _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hLeb W)).
  exact hAvg.
have hHoriz : measure_almost_everywhere nu [set t | exists a0 : \bar R,
    is_measure_integral (mu W) (real_total_integrand (fun x => G (x,t))) a0 /\ (a0 <= a%:E)%E].
  apply: (@measure_almost_everywhere_mono R RT nu hn _ _ _
    (@measure_restrict_almost_everywhere_set R RT L1 (@lebesgue_scalar_is_measure R) J))=> t ht.
  pose tau x := (t*:z+x : T).
  pose V := tau @` W.
  have hVU : V `<=` U.
    move=> y [x hx <-]; rewrite /tau addrC; exact: hPath t ht x hx.
  have hVM := @giusti_10_1_translation_patch_measurable R m (t*:z) W hW.
  have [j [hj /andP[_ hjB]]] := @menne_3_4_nonnegative_moment_restrict R T Leb hLeb U V
    (fun x => NH (F x)) a hVU hVM (fun x => inner_norm_nonnegative hH _) ha.
  have hP := @giusti_10_1_translation_patch_pushforward R m (t*:z) W.
  have hI := @giusti_8_5_scalar_measure_pullback_integral R T T tau (mu W) (mu V)
    (hm W) (addrI (t*:z)) hP _ j%:E hj.
  have e : (fun x => NH (F (tau x))) = (fun x => G (x,t)) by apply: funext=> x; rewrite /tau /G /= addrC.
  rewrite e in hI.
  by exists j%:E; rewrite lee_fin.
have hC := @finite_measure_constant_integral R RT nu hn 1 a hVol.
have hCt : I nu (fun _ => a) a.
  rewrite mulr1 in hC.
  by apply: (measure_integral_graph_equivalent _ hC)=> x v; rewrite real_total_integrand_graph.
have [j [hj /andP[_ hjB]]] := @sobolev_taylor_remainder_fubini_bound R T RT
  (mu W) nu (hm W) hn G avg (fun _ => a) a
  (fun p => inner_norm_nonnegative hH _) hProd hVert hHoriz hCt.
have hLen : measure_almost_everywhere (mu W) [set x | Len x <= avg x].
  apply: (@measure_almost_everywhere_mono R T (mu W) (hm W) _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hLeb W))=> x hx.
  have hX0 : U x.
    have hx0 := hPath 0 ltac:(by rewrite /J /= in_itv /= lexx ler01) x hx.
    by rewrite scale0r addr0 in hx0.
  have hX1 : U (x+z).
    have hx1 := hPath 1 ltac:(by rewrite /J /= in_itv /= lexx ler01) x hx.
    by rewrite scale1r in hx1.
  have hI := hAvg x hx.
  have hG := @menne_3_6_segment_gradient_length_bound R m k U u F x z (avg x) hU hu hX0 hX1 hI.
  have hA0 : 0 <= avg x.
    have hv := @total_integral_nonnegative R RT nu _ _ hn (fun t => inner_norm_nonnegative hH _) hI.
    by move: hv; rewrite lee_fin.
  have hinv : 0 <= h^-1 by rewrite invr_ge0 (ltW hh).
  change (NY (h^-1*:(u (x+z)-u x)) <= avg x).
  rewrite inner_normZ (ger0_norm hinv).
  apply: le_trans (ler_wpM2l hinv hG) _.
  have hScale : h^-1*NX z <= 1 by rewrite mulrC ler_pdivrMr ?mul1r.
  rewrite mulrA.
  by move: (ler_wpM2r hA0 hScale); rewrite mul1r.
have hDom : measure_almost_everywhere (mu W) (partial_extended_le_locus
    (partial_extended_function_absolute_value (real_total_integrand Len)) (real_total_integrand avg)).
  apply: (@measure_almost_everywhere_mono R T (mu W) (hm W) _ _ _ hLen)=> x hx.
  exists (Len x)%:E,(avg x)%:E.
  split.
  - exists (Len x)%:E; split; first by rewrite real_total_integrand_graph.
    by rewrite abse_EFin (ger0_norm (inner_norm_nonnegative hY _)).
  by rewrite real_total_integrand_graph lee_fin.
have [[c hc] _] := @measure_dominated_summable R T (mu W) (hm W) _ _ hMeas (ex_intro _ j hj) hDom.
exists c; split; first exact hc.
have hOrd : measure_almost_everywhere (mu W)
    (partial_extended_le_locus (real_total_integrand Len) (real_total_integrand avg)).
  apply: (@measure_almost_everywhere_mono R T (mu W) (hm W) _ _ _ hLen)=> x hx.
  exists (Len x)%:E,(avg x)%:E; by rewrite !real_total_integrand_graph lee_fin.
have hv := @measure_integral_monotone R T (mu W) (hm W) _ _ _ _ hc hj hOrd.
by apply: le_trans _ hjB; move: hv; rewrite lee_fin.
Qed.
End SmoothDifferenceQuotientLone.

(** The normalized time measure for the segment t in [0,1]. *)
Lemma menne_3_6_unit_time_mass (R : realType) :
  measure_restrict (@lebesgue_scalar_measure R) [set t : real_line_metric R | t \in `[0,1]] setT =
    (1:R)%:E.
Proof.
by rewrite /measure_restrict setIT lebesgue_scalar_segment ?ler01 // subr0.
Qed.
