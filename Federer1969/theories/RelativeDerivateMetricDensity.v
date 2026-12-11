(** Federer (1969), 4.1.28, p. 386,
    implication (4) to (5): the
    scalar multiplicity is the density of
    the actual variation measure. Reuse
    differentiation from 2.9.8 and the
    carrier density one from 3.2.19.
    This supporting pointwise conversion uses
    the original centered partial quotient. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import PartialFunctionUP MeasureUP MeasureBasic MeasureDerivationContext
  MeasureDerivates CenteredBallRelations CenteredBallRatioDomain NullBallLocus
  CoveringFamilyUP CoveringFamilyLaws MetricClosedBalls EuclideanBallVolume
  MetricDensities MetricDensityNumericalBounds PositiveRadiusLimits
  PositiveRadiusEventualCongruence CenteredFiniteDerivateRadiusLimits
  PositiveRadiusFiniteUnitProduct.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

(** Source for [relative_derivate_metric_density_one]:
    the density identity in 4.1.28(5),
    p. 386, derived from its original
    scalar derivate and density-one carrier.
    No boundedness of the multiplicity or
    positive lower bound is assumed here;
    its zero value is included. *)
Theorem relative_derivate_metric_density_one (R : realType)
    (X : metricType R) m (mu nu : set X -> \bar R) (a : X) (q : R) :
  is_derivation_measure mu -> is_measure nu -> (0 <= q)%R ->
  partial_function_graph
    (measure_derivate nu mu (@centered_closed_ball_relation R X)) a q%:E ->
  partial_function_graph (metric_density m mu) a 1 ->
  partial_function_graph (metric_density m nu) a q%:E.
Proof.
move=> hMu hNu hQ hDerivate [hDensityUpper hDensityLower].
have hBase := derivation_measure_law hMu.
pose f := fun r => nu (metric_closed_ball a r)/mu (metric_closed_ball a r).
pose g := metric_ball_density m mu a.
have hF : forall r, (0 < r)%R -> 0 <= f r.
  move=> r hR; rewrite /f; apply: mule_ge0.
  - exact: measure_nonnegative hNu _.
  - rewrite inve_ge0; exact: measure_nonnegative hBase _.
have hG : forall r, (0 < r)%R -> 0 <= g r.
  move=> r hR; exact: metric_ball_density_nonnegative hBase hR.
have [hFU hFL] := centered_finite_derivate_radius_limits hMu hDerivate.
have hProduct := positive_radius_finite_unit_product hQ hF hG
  hFU hFL hDensityUpper hDensityLower.
have hOutside := @centered_derivate_outside_null_ball_points R X mu nu a q%:E
  hBase hDerivate.
have hEquality (r : R) (hR : (0 < r)%R) :
    f r*g r = metric_ball_density m nu a r.
  have hMassPositive := @outside_null_ball_points_positive R X mu a r hBase hOutside hR.
  have hMassFinite : mu (metric_closed_ball a r) \is a fin_num.
    rewrite (ge0_fin_numE (measure_nonnegative hBase _)).
    exact: @derivation_measure_bounded_finite R X mu hMu _
      (@covering_closed_ball_bounded R X a r (ltW hR)).
  pose b := fine (mu (metric_closed_ball a r)).
  have hMassValue : mu (metric_closed_ball a r) = b%:E by rewrite /b fineK.
  have hB : (0 < b)%R by move: hMassPositive; rewrite hMassValue lte_fin.
  have hCancel : (b^-1)%R%:E*b%:E = 1.
    by rewrite -EFinM mulVf ?gt_eqF.
  rewrite /f /g /metric_ball_density hMassValue inver (gt_eqF hB).
  rewrite -muleA (muleA (b^-1)%R%:E b%:E _) hCancel mul1e.
  by [].
have hCongruence := @positive_radius_limits_eventual_congr R
  (fun r => f r*g r) (metric_ball_density m nu a) 1%R (@ltr01 R)
  (fun r hR => hEquality r (andP hR).1).
split.
- change (positive_radius_upper_limit (metric_ball_density m nu a) = q%:E).
  exact: eq_trans (esym hCongruence.1) hProduct.1.
- change (positive_radius_lower_limit (metric_ball_density m nu a) = q%:E).
  exact: eq_trans (esym hCongruence.2) hProduct.2.
Qed.
