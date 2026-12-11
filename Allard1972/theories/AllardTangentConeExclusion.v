(** Allard (1972), end of the proof of 5.5(1), p. 451.
    A closed cone whose compact unit truncation has zero
    mass in every tangent has zero density in the original
    measure. Its interior directions are excluded from
    the approximate tangent cone by Federer 3.2.16. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness MetricDensities
  MetricDensityNumericalBounds MetricClosedBalls EuclideanClosedBallCompact NormMetric
  EuclideanBallVolume TangentConeUP MeasureApproximateTangentUP PartialFunctionUP
  MeasureUP MeasureBasic MeasureRestriction PositiveRadiusLimitBounds.
From Allard Require Import AllardGrassmann AllardVarifolds AllardVarifoldBlowup
  AllardVarifoldTangents AllardBlowupSubsequence AllardExtendedLimits AllardMetricDensityRepresentation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TangentConeExclusion.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation F := (real_norm_metric_space hN).
Local Notation GB := (grassmann_bundle R n k).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Variables (V : set GB -> \bar R) (a : X).
Local Notation mu := (varifold_weight V).
Variable D : set X.
Local Notation K := (D `&` metric_closed_ball (0:X) 1).
Local Notation S := [set x : X | ~ D (x-a)].
Local Notation rho := (measure_restrict mu (~` S)).

Theorem allard_5_5_exclude_cone_interior :
  is_varifold V -> (upper_metric_density k mu a < +oo)%E ->
  closed D -> (forall c x, 0 < c -> (D (c *: x) <-> D x)) ->
  (forall W, varifold_tangents V a W -> varifold_weight W K = 0%E) ->
  forall v, interior D v -> ~ measure_approximate_tangent_cone hN mu k a v.
Proof.
move=> is_V upper closed_D conical null_tangents v Dv.
have [measure_mu _] := allard_3_1 is_V.
have measure_rho := measure_restrict_is_measure measure_mu (~` S).
have compact_K : compact K.
  rewrite setIC; exact: compact_closedI (@euclidean_closed_metric_ball_compact R n 0 1) closed_D.
have alpha0 := (euclidean_unit_ball_volumeE R k).2.
have negligible : partial_function_graph (@metric_density R X k rho) a 0%E.
  have nonnegative : (0 <= lower_metric_density k rho a)%E.
    apply: positive_radius_lower_nonnegative=> r r0.
    exact: (@metric_ball_density_nonnegative R X k rho a r measure_rho r0).
  have upper_zero : (upper_metric_density k rho a <= 0)%E.
    apply: ereal_ge_real_approx=> e e0.
    have e0r : 0 < e by move: e0; rewrite lte_fin.
    have [b [b1 small]] := @allard_blowup_compact_mass_vanish R n k V a K
      is_V upper compact_K null_tangents (e*alpha) (mulr_gt0 e0r alpha0).
    have b0 := lt_le_trans ltr01 b1.
    have inv_b0 : 0 < b^-1 by rewrite invr_gt0.
    apply: (@positive_radius_upper_eventual_bound R (metric_ball_density k rho a) e%:E b^-1 inv_b0).
    move=> r /andP [r0 rb].
    have inv0 : 0 < r^-1 by rewrite invr_gt0.
    have b_inv : b <= r^-1.
      apply: ltW; rewrite -[r^-1]mul1r ltr_pdivlMr //.
      by move: rb; rewrite -[b^-1]mul1r ltr_pdivlMr // (mulrC r b).
    have pre : [set x : X | K (r^-1 *: (x-a))] =
        (~` S) `&` metric_closed_ball a r.
      apply/seteqP; split=> x.
      - move=> [Dscale close]; split.
        + move=> off_away; apply: off_away.
          exact: (conical _ _ inv0).1 Dscale.
        + change (is_true (mdist (0:X) (r^-1 *: (x-a) : X) <= 1)) in close.
          rewrite inner_metric_distanceE sub0r inner_normN inner_normZ (gtr0_norm inv0) in close.
          change (is_true (mdist a x <= r)).
          by rewrite inner_metric_distanceE -[a-x]opprB inner_normN;
            move: close; rewrite mulrC ler_pdivrMr ?mul1r.
      - move=> [not_S close]; split.
        + apply: (conical _ _ inv0).2.
          by apply: contrapT=> off_away; exact: not_S.
        + change (is_true (mdist (0:X) (r^-1 *: (x-a) : X) <= 1)).
          rewrite inner_metric_distanceE sub0r inner_normN inner_normZ (gtr0_norm inv0)
            mulrC ler_pdivrMr // mul1r.
          change (is_true (mdist a x <= r)) in close.
          by move: close; rewrite inner_metric_distanceE -[a-x]opprB inner_normN.
    have rescaled := small _ b_inv.
    rewrite (@varifold_blowup_weight R n k V a (r^-1) K is_V inv0) pre
      exprVn -/rho in rescaled.
    have scale0 : (0 <= (r^+k)%:E)%E by rewrite lee_fin exprn_ge0 ?ltW.
    have scaled := lee_wpmul2l scale0 rescaled.
    have power_ne : r^+k != 0 by rewrite gt_eqF ?exprn_gt0.
    rewrite muleA -!EFinM (mulfV power_ne) mul1e in scaled.
    have denom0 := metric_ball_density_denominator_positive k r0.
    rewrite /metric_ball_density inver (gt_eqF denom0) (lee_pdivrMr _ _ denom0) -EFinM.
    have equal : r^+k*(e*alpha) = e*(alpha*r^+k) by rewrite mulrC mulrA.
    by rewrite equal in scaled.
  apply/metric_density_graph; split; apply/le_anti/andP; split.
  - exact: upper_zero.
  - exact: le_trans nonnegative (metric_densities_ordered k rho a).
  - exact: le_trans (metric_densities_ordered k rho a) upper_zero.
  - exact: nonnegative.
have negligible_F : partial_function_graph (@metric_density R F k rho) a 0%E.
  exact: (@allard_density_graph_inner_norm R n k a rho 0%E).2 negligible.
move=> tangent.
have [e e0 inside] := (metricType_numDomainType.nbhs_mdistP v D).1 Dv.
have [x [c [Sx [c0 [_ close]]]]] := tangent S negligible_F e e0.
apply: Sx; apply: (conical c (x-a) c0).1.
have distance : mdist (v:X) (c *: (x-a) : X) < e.
  by rewrite inner_metric_distanceE -[v-c *: (x-a)]opprB inner_normN.
exact: (inside _ distance).
Qed.

End TangentConeExclusion.
