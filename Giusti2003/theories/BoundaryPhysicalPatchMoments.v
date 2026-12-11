(** Giusti (2003), section 8.5 and the regular-boundary argument
    in section 10.3. Restrict a chart moment to the image of the
    physical patch and use the exact Jacobian-one change of variables. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerMetric InnerNorm InnerProductUP Hom EuclideanLebesgueDimensions MeasureUP
  MeasureRestriction MeasureIntegralUP MeasurableFunctionUP PartialFunctionBasic SummableRealFunctionUP.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartLipschitz BallBoundaryChartImage BoundarySquareRestriction.
From Giusti2003 Require Import InteriorHessianMomentRestriction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryPhysicalPatchMoments.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation small := (@giusti_8_5_ball_chart_smaller_strip R n r).
Variables (P Q : set E).
Hypotheses (hP : P `<=` small) (hPM : measure_measurable Leb P) (hPQ : chart @` P `<=` Q).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W f a := (is_measure_integral (mu W) (real_total_integrand f) a%:E).
Local Notation M W F := (is_measure_measurable_function (mu W) (partial_function_total (F : E -> HT))).
Local Notation square F := (fun x => (NH (F x))^+2).
Local Notation full G := (fun x => \sum_(i < m) (NH (G i x))^+2).
Local Notation pull F := (fun x => F (chart x)).

Theorem giusti_10_13_physical_patch_gradient_moment (F : E -> H) b :
  M Q F -> I Q (square F) b ->
  exists q, I P (square (pull F)) q /\ q <= b.
Proof.
move=> hF hb.
have [hV _] := @giusti_8_5_ball_chart_measurable_image R n r hr P hP hPM.
have [_ [q [hq hQ]]] := @giusti_10_3_square_moment_restrict R E H _ hH Leb hLeb Q (chart @` P) hPQ hV F b hF hb.
exists q; split; last exact hQ.
exact: (@giusti_8_5_ball_chart_change_of_variables R n r hr P (square F) q%:E hP).2 hq.
Qed.

Theorem giusti_10_13_physical_patch_hessian_moment (G : 'I_m -> E -> H) b :
  (forall i, M Q (G i)) -> I Q (full G) b ->
  exists q, I P (full (fun i => pull (G i))) q /\ q <= b.
Proof.
move=> hG hb.
have [hV _] := @giusti_8_5_ball_chart_measurable_image R n r hr P hP hPM.
have [q [_ [hq hQ]]] := @giusti_10_38_hessian_moment_restrict R E m k Leb hLeb Q (chart @` P) hPQ hV G b hG hb.
exists (\sum_i q i); split; last exact hQ.
exact: (@giusti_8_5_ball_chart_change_of_variables R n r hr P (full G) (\sum_i q i)%:E hP).2 hq.
Qed.
End BoundaryPhysicalPatchMoments.
