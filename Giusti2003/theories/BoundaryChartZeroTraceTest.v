(** Giusti (2003), section 8.5, p. 284, and Theorem 10.3, p. 352.
    A smooth compactly supported approximant to the zero-trace
    solution gives a smooth compact test on the flat half-space
    after pulling back and applying a cutoff inside the chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateSplit
  FiniteCoordinates EuclideanCoordinateHom SphereIntegralParametric InnerMetric InnerNorm InnerNormedTopology InnerNormTopologyAdapters
  HilbertFormCompactness RealNormUP NormMetric EuclideanDistributionMeasureContext
  NormRegularity NormRegularityOperations NormRegularityBilinear NormRegularityLocal
  NormClassZeroTopology NormDifferentialUP NormBoundedLinearTopology EllipticSystemForms EllipticTestExtension.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartZeroTraceTest.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation normal := (@coordinate_head R n).
Local Notation half := [set x : E | 0 < normal x].
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation strip := (@giusti_8_5_ball_chart_strip R n r).
Local Notation ball := [set x : E | `|x| < r].
Lemma giusti_8_5_flat_half_space_interior x : half x -> norm_domain_interior NX half x.
Proof.
move=> hx; exists (normal x); split; first exact: hx.
move=> y hy.
have h := @euclidean_coordinate_bound R n.+1 y ord0.
rewrite coordinate_basis_inner_norm mulr1 in h.
have hY : `|normal y| < normal x := le_lt_trans h hy.
have hNeg := ler_norm (-(normal y)).
rewrite normrN in hNeg.
change (is_true (0 < normal (x+y))).
change (is_true (0 < (x+y) ord0)); rewrite ffunE; change (is_true (0 < normal x+normal y)).
lra.
Qed.

Local Lemma giusti_8_5_chart_compact_image (K : set E) :
  K `<=` strip -> compact K -> compact (chart @` K).
Proof.
move=> hK hCompact.
apply: (@continuous_compact [the topologicalType of E] [the topologicalType of E] chart K); last exact: hCompact.
apply: (@continuous_in_subspaceT [the topologicalType of E] [the topologicalType of E] K chart).
move=> x; rewrite inE=> hx.
have h := @norm_class_zero_continuous_at R X X NX NX GX GX strip chart x
  (norm_class_continuous (@giusti_8_5_ball_boundary_chart_regular R n r hr 0%N)) (hK x hx).
exact: (continuous_comp (@euclidean_distribution_inner_to_norm R n.+1 x)
  (continuous_comp h (@euclidean_distribution_norm_to_inner R n.+1 (chart x)))).
Qed.

Theorem giusti_10_3_chart_zero_trace_test (theta : X -> Y) (chi : X -> R^o) (K : set E) :
  is_elliptic_system_test ball theta -> norm_class_all_orders GX GS setT chi ->
  compact K -> K `<=` strip -> (forall x, ~ K x -> chi x = 0) ->
  is_elliptic_system_test half (fun x => chi x*:theta (chart x)).
Proof.
move=> hTheta hChi hK hKS hOff.
pose v x := chi x*:theta (chart x).
have [hFull _] := @elliptic_test_whole_extension R n.+1 k ball theta hTheta.
have hKClosed : closed K := compact_closed (@metric_hausdorff R E) hK.
have hWhole : norm_class_all_orders GX GY setT v.
  move=> j; apply: norm_class_local_representatives=> x _.
  case: (pselect (strip x))=> hx.
  - exists strip,v; split=> //; split; first by [].
    split; last by [].
    have hChart := @giusti_8_5_ball_boundary_chart_regular R n r hr j.
    have hComp := @norm_class_composition R X X Y NX NX NY GX GX GY
      strip setT chart theta j hChart (hFull j).
    have hInterior y (hy : strip y) := (@norm_class_continuous R X X NX NX GX GX strip chart j hChart y hy).1.
    have hRestricted := @norm_class_open_restriction R X Y NX NY GX GY _ strip _ j
      (fun y hy => conj hy Logic.I) hInterior hComp.
    have hChiR := @norm_class_open_restriction R X R^o NX NS GX GS setT strip chi j
      (fun _ _ => Logic.I) hInterior (hChi j).
    exact: (@norm_class_scalar_product R X Y NX NY GX GY strip chi _ j hChiR hRestricted).
  have hxK : ~ K x by move=> hxK; exact: hx (hKS x hxK).
  have hOpen : @open XT (~` K)%classic :=
    (@inner_norm_openP R X _ hX (~` K)%classic).1 (closed_openC hKClosed).
  have hInterior y (hy : ~ K y) : norm_domain_interior NX (~` K)%classic y.
    apply: (norm_domain_interior_neighbourhood GX (~` K)%classic y).2.
    by rewrite openE in hOpen; exact: hOpen y hy.
  exists (~` K)%classic, (fun _ : X => (0 : Y)); split=> //; split; first by [].
  split; first exact: norm_class_constant hInterior.
  by move=> y hy; rewrite /v hOff // scale0r.
split.
- move=> j; exact: (@norm_class_open_restriction R X Y NX NY GX GY setT half v j
    (fun _ _ => Logic.I) giusti_8_5_flat_half_space_interior (hWhole j)).
have [_ [C [hC [hCB hCOff]]]] := hTheta.
pose S := C `&` (chart @` K).
have hSC : @compact E S := compact_closedI hC
  (compact_closed (@metric_hausdorff R E) (giusti_8_5_chart_compact_image hKS hK)).
have hSS : S `<=` strip.
  move=> y [_ [x hx <-]]; exact: (@giusti_8_5_ball_boundary_chart_strip R n r x (hKS x hx)).
exists (chart @` S); split; first exact: giusti_8_5_chart_compact_image hSS hSC.
split.
- move=> x [y [hyC [q hq eqY]] eqX].
  rewrite -eqX -eqY giusti_8_5_ball_boundary_chart_involutive.
  have hCq : C (chart q) by rewrite eqY.
  pose z := @coordinate_tail R n q.
  pose t := normal q.
  have eQ : @euclidean_join R n (z,t) = q := @euclidean_splitK R n q.
  have hZ : `|(z : inner_metric_space (@euclidean_inner_productP R n))| < r := hKS q hq.
  have hBall : `|chart (@euclidean_join R n (z,t))| < r.
    by rewrite eQ; exact: hCB (chart q) hCq.
  rewrite (@giusti_8_5_ball_boundary_chart_inside R n r hr z t hZ) in hBall.
  exact: (andP hBall).1.
move=> x hx.
case: (pselect (K x))=> hxK; last by rewrite /v hOff // scale0r.
have hNot : ~ C (chart x).
  move=> hCx; apply: hx.
  exists (chart x); first by split; [exact: hCx | exists x].
  exact: giusti_8_5_ball_boundary_chart_involutive.
by rewrite /v hCOff // scaler0.
Qed.
End BoundaryChartZeroTraceTest.
