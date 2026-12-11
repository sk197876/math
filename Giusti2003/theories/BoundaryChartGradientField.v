(** Giusti (2003), section 8.5, p. 284, and Theorem 10.3, p. 352.
    The actual transformed gradient has a measurable representative
    and a quadratic bound on the flattened patch. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology HilbertFormCompactness RealNormUP NormMetric
  Hom NormDifferentialUP CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP EllipticTestGradient EllipticLocalMeasurability EllipticL2SquaredIntegral.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity BallBoundaryChartLipschitz
  BallBoundaryChartImage BoundaryChartEnergyIntegral BoundaryChartPatchRestriction BoundarySquareRestriction.
From Giusti2003 Require Import BoundaryChartApproximation BoundaryChartPullbackMoment BoundaryMeasurableComposition.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartGradientField.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation H := (Hom X (R_n R k)).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation dotH := (@euclidean_hom_inner_product R n.+1 k).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation dotD := (@euclidean_hom_inner_product R n.+1 n.+1).
Local Notation hD := (@euclidean_hom_inner_productP R n.+1 n.+1).
Local Notation NH := (inner_norm hH).
Local Notation ND := (inner_norm hD).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n.+1).
Local Notation normal := (@coordinate_head R n).
Local Notation half := [set x : E | 0 < normal x].
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation ball := [set x : E | `|x| < r].
Local Notation small := (@giusti_8_5_ball_chart_smaller_strip R n r).
Local Notation strip := (@giusti_8_5_ball_chart_strip R n r).
Local Notation D := (@current_map_differential R n.+1 n.+1 strip chart).
Variable K : set E.
Hypotheses (hKM : measure_measurable Leb K) (hK : forall x, K x -> `|x| < r/2)
  (hStrip : small `<=` strip).
Local Notation P := (half `&` K).
Local Notation B := (chart @` P).
Local Notation mu := (measure_restrict Leb P).
Local Notation nu := (measure_restrict Leb ball).
Local Notation rho := (measure_restrict Leb B).
Local Notation hm := (measure_restrict_is_measure hLeb P).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Local Notation M gamma T f := (is_measure_measurable_function gamma (partial_function_total (f : E -> T))).
Local Notation HT := (inner_metric_space hH).
Local Notation HD := (inner_metric_space hD).
Local Notation SqH F := (fun x => (NH (F x))^+2).
Local Notation Push F := (@giusti_8_5_chart_gradient R n k r D F).
Local Notation c := (Num.sqrt (n.+1)%:R*3 : R).
Local Notation B0 := ((n.+1)%:R*c^+2).

Theorem giusti_8_5_chart_gradient_field_moment (G : E -> HT) a :
  M nu HT G -> I nu (SqH G) a ->
  M mu HT (Push G) /\ exists b, I mu (SqH (Push G)) b /\ 0 <= b <= B0*a.
Proof.
move=> hG ha.
have [hP [hBU hBM]] := @giusti_8_5_localised_patch_geometry R n r hr K hKM hK.
have hPS := subset_trans hP hStrip.
have [hGB [d [hd hda]]] := @giusti_10_3_square_moment_restrict R E H dotH hH Leb hLeb ball B hBU hBM G a hG ha.
have [hGc _] := @giusti_8_5_chart_pullback_square_moment R n r hr K hKM hK H dotH hH G a hG ha.
have hC := @giusti_8_5_ball_boundary_chart_regular R n r hr 1%N.
have hDC := @elliptic_gradient_hilbert_continuous R n.+1 n.+1 strip chart hC.
have hDM := @elliptic_restricted_continuous_field_measurable R n.+1 _ dotD hD strip P D hPS hDC.
have hM := @giusti_8_5_measurable_hilbert_composition R E n.+1 n.+1 k mu hm
  (fun x => G (chart x)) D hGc hDM.
split; first exact: hM.
have hS := (@elliptic_total_l2_squared_integral R E mu H dotH hH (Push G) hm hM).1.
have hc : 0 <= c by rewrite mulr_ge0 ?sqrtr_ge0 ?ler0n.
have hBound x (hx : P x) : ND (D x) <= c.
  have hFD := @current_map_differential_actual R n.+1 n.+1 strip chart
    (@giusti_8_5_ball_boundary_chart_regular R n r hr) x (@hPS x hx).
  exact: (@giusti_8_5_spherical_differential_hilbert_norm R n r x (D x) hr (@hP x hx) hFD).
have [b [hb /andP[hb0 hBd]]] := @giusti_8_5_chart_gradient_square_moment R n k r hr P hP D c hc hBound G d hd hS.
exists b; split=> //.
have hC0 : 0 <= B0 by rewrite mulr_ge0 ?ler0n ?sqr_ge0.
by rewrite hb0 (le_trans hBd (@ler_wpM2l R B0 hC0 _ _ hda)).
Qed.
End BoundaryChartGradientField.
