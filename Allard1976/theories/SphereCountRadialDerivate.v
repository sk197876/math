(** Allard and Almgren (1976), proof of 3(2)–(4), p. 90,
    before (6). Compare the annular lower bound with the
    Lebesgue derivate of the radial pushforward. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring lra set_interval.
From Federer Require Import RealMetricBackground CoveringFamilyUP MetricClosedBalls MetricDiameterUP MetricDiameter
  MeasureUP MeasureBasic MeasurePushforward PartialFunctionUP MeasureDerivates CoveringFiniteLimitBounds
  ScalarIntervalDerivationContext ScalarLebesgueBallContext LebesgueScalarMeasure EuclideanLebesgueBoxes
  PositiveRadiusLimits NonnegativeSum ExtendedRealBounds.
From Allard1976 Require Import SphereAnnulusCount.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SphereCountRadialDerivate.
Variables (R : realType) (X : metricType R) (mu : set X -> \bar R) (a : X).
Local Notation Y := (real_line_metric R).
Local Notation radius := (fun x : X => (mdist a x : Y)).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation psi := (measure_pushforward radius mu).
Local Notation V := (@scalar_nondegenerate_interval_relation R).
Local Notation B y h := (@metric_open_ball R X y h).
Local Notation annulus r h := [set y : X | r-h < mdist a y < r+h].
Local Notation scaled A h := ((mu A * (2*h)^-1%:E)%E).
Local Notation ratio := (measure_ratio_function psi L).

Theorem allard_almgren_3_6_count_below_radial_derivate (S : set X) (r v : R) :
  is_measure mu -> (forall y h, measure_measurable mu (B y h)) ->
  (forall x, S x -> mdist a x = r) ->
  (forall x, S x -> (1 <= positive_radius_lower_limit (fun h => scaled (B x h) h))%E) ->
  partial_function_graph (measure_derivate psi L V) r v%:E ->
  (nonnegative_sum S (fun _ => 1%E) <= v%:E)%E.
Proof.
move=> measure_mu measurable_ball on_sphere density derivative.
have lower := @allard_almgren_3_6_annular_count_lower R X mu measure_mu measurable_ball a r S on_sphere density.
apply: le_trans lower _.
have eventual e (e0 : 0 < e) :
    exists d : R, 0 < d /\ forall h, 0 < h < d -> (scaled (annulus r h) h <= (v+e)%:E)%E.
  have [d [d0 bound]] := @covering_finite_limit_small_values R Y V ratio r v e derivative e0.
  have d2 : 0 < d/2 by rewrite divr_gt0 ?ltr0n.
  exists (d/2); split=> // h /andP[h0 hd].
  pose J := (`[r-h,r+h]%classic : set Y).
  have length0 : 0 < 2*h := mulr_gt0 (ltr0n R 2) h0.
  have length : L J = (2*h)%:E.
    have endpoints : r-h <= r+h by lra.
    rewrite /J (lebesgue_scalar_segment endpoints).
    by have -> : r+h-(r-h) = 2*h by ring.
  have relation : V r J.
    exists (r-h),(r+h); split.
    - by lra.
    by split=> //; apply/andP; split; lra.
  have J_ball : J = @metric_closed_ball R Y r h.
    by rewrite scalar_metric_closed_ball_interval.
  have J_small : (extended_metric_diameter J < d%:E)%E.
    have two_h_d : ((2*h)%:E < d%:E)%E by rewrite lte_fin; lra.
    apply: le_lt_trans _ two_h_d.
    rewrite J_ball.
    apply: (metric_diameter_least (extended_metric_diameter_specification _)); first by rewrite lee_fin ltW.
    move=> y z y_in z_in; rewrite lee_fin.
    have add_h : h + h = 2 * h by ring.
    by rewrite -add_h; exact: metric_closed_ball_diameter_bound y_in z_in.
  have value : partial_function_graph ratio J (psi J / (2*h)%:E)%E.
    have graph := @measure_ratio_positive_finite_denominator R Y psi L J
      (ltac:(by rewrite length lte_fin)) (ltac:(by rewrite length)).
    by rewrite length in graph.
  have point := ltW (bound J _ relation J_small value).2.
  have inclusion : annulus r h `<=` radius @^-1` J.
    move=> y /andP[low high].
    change (J (radius y)).
    by rewrite /J set_itvcc; apply/andP; split; exact: ltW.
  have cap := measure_mono measure_mu inclusion.
  have inv_h0 : (0 <= ((2*h)^-1)%:E)%E by rewrite lee_fin invr_ge0 ltW.
  rewrite inver ?gt_eqF // /measure_pushforward in point.
  exact: (le_trans (lee_wpmul2r inv_h0 cap) point).
rewrite leNgt; apply/negP=> v_less.
have [e [e0 gap]] : exists e : R, 0 < e /\
    ((v+e)%:E < positive_radius_lower_limit (fun h => scaled (annulus r h) h))%E.
  case E : (positive_radius_lower_limit (fun h => scaled (annulus r h) h)) v_less=> [w| |].
  - rewrite lte_fin=> vw.
    exists ((w-v)/2); split; first by rewrite divr_gt0 ?ltr0n // subr_gt0.
    by rewrite lte_fin; lra.
  - by move=> _; exists 1; split; [exact: ltr01|rewrite ltry].
  by rewrite ltNge leNye.
have [d [d0 close]] := eventual e e0.
have bound := @positive_radius_upper_le_level R (fun h => scaled (annulus r h) h) d d0.
have upper : (positive_radius_lower_limit (fun h => scaled (annulus r h) h) <= (v+e)%:E)%E.
  apply: le_trans (le_trans (positive_radius_limits_ordered _) bound) _.
  by apply: extended_real_sup_least=> z [h [near ->]]; exact: close.
by move: (lt_le_trans gap upper); rewrite ltxx.
Qed.

End SphereCountRadialDerivate.
