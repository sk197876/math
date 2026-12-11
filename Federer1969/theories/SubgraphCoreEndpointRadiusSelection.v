(** Federer (1969), 4.5.9(5), pp. 491–492. The upper-integral
    estimate on a strict interval selects a radius with controlled
    slice mass and any conull slice property. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import RealMetricBackground LebesgueScalarMeasure
  EuclideanLebesgueBoxes LebesgueIntervalCharacteristics
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureUpperIntegralMonotone MeasureSubsetIntegral MeasureIntegralBounds
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension
  PartialExtendedOrderLoci
  ExtendedRealOrderTopology CurrentSliceFlatLength.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [subgraph_core_endpoint_radius_selection]: the
    quantitative radius choice from 4.2.1 for the endpoint
    projection in 4.5.9(5), p. 491. The positive slack also covers
    the case of zero total variation in the interval. *)
Lemma subgraph_core_endpoint_radius_selection (R : realType)
    (u : R -> \bar R) (F : set R) a b c e :
  a < b -> 0 <= c -> 0 < e ->
  measure_almost_everywhere (@lebesgue_scalar_measure R) F ->
  (measure_subset_upper_integral (@lebesgue_scalar_measure R) `]a,b[
    (partial_function_total u) <= c%:E)%E ->
  exists r : R, (a < r < b) /\ F r /\ (u r <= (c/(b-a) + e)%:E)%E.
Proof.
move=> hab hc he hF hInt.
pose L := @lebesgue_scalar_measure R.
pose hm := @lebesgue_scalar_is_measure R.
pose I : set R := [set x : R | x \in `]a,b[ ].
pose t := c / (b-a) + e.
have hl : 0 < b-a by rewrite subr_gt0.
have ht : 0 < t by rewrite /t; exact: ltr_wpDl (divr_ge0 hc (ltW hl)) he.
apply: contrapT=> hNo.
pose U := partial_function_zero_extension (0 : extended_real_line R) I
  (partial_function_total u).
pose V := partial_function_zero_extension (0 : extended_real_line R) I
  (partial_function_total (fun _ : R => t%:E)).
have hPoint : measure_almost_everywhere L (partial_extended_le_locus V U).
  apply: (measure_almost_everywhere_mono hm _ hF)=> x hx.
  case: (pselect (I x))=> hI.
  - exists t%:E, (u x); split; first
      by apply/partial_function_zero_extension_graph; left.
    split; first by apply/partial_function_zero_extension_graph; left.
    apply: ltW; rewrite ltNge; apply/negP=> hLe; apply: hNo.
    exists x; split; last by split.
    change (is_true (x \in `]a,b[)) in hI.
    by move: hI; rewrite in_itv.
  exists 0%E, 0%E; split; first
    by apply/partial_function_zero_extension_graph; right.
  split; last exact: lexx.
  by apply/partial_function_zero_extension_graph; right.
have h := @measure_upper_integral_monotone R _ L hm V U hPoint.
change (is_true
  (measure_subset_upper_integral L I
    (partial_function_total (fun _ : R => t%:E)) <=
  measure_subset_upper_integral L I (partial_function_total u))%E) in h.
have hT : (0 <= t%:E)%E by rewrite lee_fin ltW.
have hI : measure_measurable L I := @lebesgue_open_interval_measurable R a b.
have hLen : L I = (b-a)%:E := @lebesgue_scalar_open_interval R a b (ltW hab).
have eInt := @current_slice_lebesgue_upper_constant R I t%:E hI hT.
change (measure_subset_upper_integral L I
  (partial_function_total (fun _ : R => t%:E)) = (t%:E * L I)%E) in eInt.
rewrite hLen in eInt.
rewrite eInt in h.
have htC := le_trans h hInt.
rewrite -EFinM lee_fin /t mulrDl divfK ?gt_eqF // in htC.
by move: htC; rewrite leNgt ltrDl mulr_gt0.
Qed.
