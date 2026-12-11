(** Federer (1969), 4.3.17(1), p. 457. Positive multiplicity
    scales the actual metric density and preserves the actual
    approximate tangent cone, including all test sets. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric MetricDensities
  PositiveRadiusLimits PositiveScalarExtendedSupremum ExtendedRealBounds
  CurrentSliceLimitAlgebra
  MeasureUP MeasureRestriction MeasureScaleIntegral PartialFunctionUP
  MeasureApproximateTangentUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [current_tangent_radius_limits_scale]:
    Upper and lower radius limits commute with the positive multiplicity of
    a polyhedral cell in 4.3.17(1), p. 457. *)
Lemma current_tangent_radius_limits_scale (R : realType) (f : R -> \bar R)
    (c : R) : 0 < c ->
  positive_radius_upper_limit (fun r => (c%:E * f r)%E) =
    (c%:E * positive_radius_upper_limit f)%E /\
  positive_radius_lower_limit (fun r => (c%:E * f r)%E) =
    (c%:E * positive_radius_lower_limit f)%E.
Proof.
move=> hc.
pose F z := (c%:E * z)%E.
pose g r := F (f r).
have e e0 : positive_radius_values g e0 = F @` positive_radius_values f e0.
  apply/seteqP; split=> z.
  - move=> [r [hr ->]]; exists (f r); [by exists r|reflexivity].
  move=> [b [r [hr ->]] <-]; by exists r.
split; last exact: (@current_slice_lower_limit_positive_scale R f c hc).
rewrite /positive_radius_upper_limit.
rewrite -(@current_slice_infimum_positive_scale R _ c hc).
congr extended_real_inf; apply/seteqP; split=> x.
- move=> [r [hr ->]]; rewrite e extended_real_sup_positive_scalar //.
  by exists (extended_real_sup (positive_radius_values f r)); first exists r.
move=> [z [r [hr ->]] <-]; exists r; split; first exact hr.
by rewrite e extended_real_sup_positive_scalar.
Qed.

(** Source for [current_tangent_metric_density_scale]:
    The metric density of the weighted cell in 4.3.17(1), p. 457, scales by
    its positive multiplicity. *)
Lemma current_tangent_metric_density_scale (R : realType) (X : metricType R)
    m (mu : set X -> \bar R) (a : X) (c : R) (d : \bar R) :
  0 < c -> partial_function_graph (@metric_density R X m mu) a d ->
  partial_function_graph (@metric_density R X m (measure_scale c mu)) a
    (c%:E * d)%E.
Proof.
move=> hc [hU hL].
apply/metric_density_graph.
rewrite /upper_metric_density /lower_metric_density.
have e r : @metric_ball_density R X m (measure_scale c mu) a r =
    (c%:E * @metric_ball_density R X m mu a r)%E.
  by rewrite /metric_ball_density /measure_scale muleA.
rewrite (funext e).
have [he0 he1] := @current_tangent_radius_limits_scale R
  (@metric_ball_density R X m mu a) c hc.
by rewrite he0 he1 -/(@upper_metric_density R X m mu a)
  -/(@lower_metric_density R X m mu a) hU hL.
Qed.

(** Source for [current_tangent_approximate_tangent_scale]:
    The positive multiplicity of a cell leaves the negligible sets in the
    tangent of 4.3.17(1), p. 457, unchanged. *)
Lemma current_tangent_approximate_tangent_scale (R : realType)
    (X : lmodType R) (NX : X -> R) (hNX : is_real_norm NX)
    m (mu : set X -> \bar R) (a : X) (c : R) : 0 < c ->
  measure_approximate_tangent_cone hNX (measure_scale c mu) m a =
  measure_approximate_tangent_cone hNX mu m a.
Proof.
move=> hc.
pose XT := real_norm_metric_space hNX.
rewrite /measure_approximate_tangent_cone.
have hInv : 0 < c^-1 by rewrite invr_gt0.
apply/seteqP; split=> v hv A hA; apply: hv.
- have h := @current_tangent_metric_density_scale R XT m
    (measure_restrict mu (~` A)) a c 0%E hc hA.
  by rewrite /measure_restrict /measure_scale mule0 in h.
have h := @current_tangent_metric_density_scale R XT m
  (measure_restrict (measure_scale c mu) (~` A)) a c^-1 0%E hInv hA.
change (partial_function_graph (@metric_density R XT m
  (measure_scale c^-1 (measure_scale c (measure_restrict mu (~` A))))) a
  ((c^-1)%:E * 0)%E) in h.
by rewrite measure_scale_inverse // mule0 in h.
Qed.
