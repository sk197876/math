(** Allard (1972), end of the proof of 5.5(1), p. 451.
    A direction in a positive plane tangent lies in the
    approximate tangent cone. A directional neighbourhood
    has positive limiting mass, so its original density
    is positive by 2.6(2)(c) and the blowup weight formula. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology sequences normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness Hom NormMetric MetricDensities MetricDensityZero
  MetricDensityNumericalBounds MetricClosedBalls CoveringFamilyUP EuclideanClosedBallCompact
  EuclideanMetricSeparability EuclideanBallVolume
  MeasureApproximateTangentUP MeasureApproximateTangentCriterion
  MeasureUP MeasureBasic MeasureRestriction RadonMeasureUP HausdorffMeasure.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold
  AllardVarifoldBlowup AllardVarifoldTangents AllardWeakConvergence
  AllardPlaneCarrier AllardPlaneDiskAtCentre AllardExtendedLimits
  AllardTangentConeExclusion AllardMetricDensityRepresentation AllardBesicovitchMeasures.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Import numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PlaneDirectionsInTangent.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation XN := (real_norm_metric_space hN).
Local Notation GB := (grassmann_bundle R n k).
Local Notation H := (@hausdorff_measure R X k).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Variables (V W : set GB -> \bar R) (a : X) (d : R).
Variable T : projection_grassmann R n k.
Local Notation F := [set x : X | (set_val T : Hom E E) x = x].
Local Notation mu := (varifold_weight V).
Local Notation rho := (varifold_weight W).

Theorem allard_5_5_plane_directions_in_tangent :
  (0 < k)%N -> is_varifold V -> varifold_tangents V a W -> 0 < d ->
  (forall A, W A = (d%:E * @set_varifold R n k F A)%E) ->
  F `<=` measure_approximate_tangent_cone hN mu k a.
Proof.
move=> k0 is_V tangent d0 plane v Fv.
have [measure_mu _] := allard_3_1 is_V.
have [is_W [c [c0 infinite weak]]] :=
  (@varifold_tangents_blowup R n k V a W is_V).1 tangent.
have [measure_rho radon_rho] := allard_3_1 is_W.
have is_V_ i := @varifold_blowup_varifold R n k V a (c i) is_V (c0 i).
have weight_weak := varifold_weight_weak_cvg is_V_ is_W weak.
have [D [countable_D dense_D]] := euclidean_metric_separable R n.
have [open_bound _] := (allard_2_6_2_c countable_D dense_D
  (@euclidean_metric_locally_compact R n) (fun i => varifold_weight_allard_radon (is_V_ i))
  (varifold_weight_allard_radon is_W)).1 weight_weak.
apply/(@measure_approximate_tangent_directional_criterion R E N hN mu k a v measure_mu).
move=> e e0.
pose G := @metric_open_ball R X v e.
have open_G := @metric_open_ball_open R X v e.
have vG : G v by change (mdist v v < e); rewrite mdistxx.
pose Dv := approximate_direction_cone N a v e.
pose nu := measure_restrict mu Dv.
have measure_nu := measure_restrict_is_measure measure_mu Dv.
have rho_G : (0 < rho G)%E.
  have weight := plane ((@grassmann_bundle_point R n k) @^-1` G).
  change (rho G = (d%:E * varifold_weight (@set_varifold R n k F) G)%E) in weight.
  rewrite weight (@set_varifold_weight R n k F (@allard_plane_carrier_rectifiable R n k T k0))
    /measure_restrict.
  apply: mule_gt0; first by rewrite lte_fin.
  exact: (@allard_plane_open_neighbourhood_positive R n k T G v open_G Fv vG).
pose b := N v+e.
have b0 : 0 < b := ltr_pwDr e0 (inner_norm_nonnegative IP v).
have G_b : G `<=` metric_closed_ball (0:X) b.
  move=> x Gx.
  change (mdist (0:X) x <= b).
  apply: le_trans (metric_triangle (0:X) v x) _.
  rewrite inner_metric_distanceE sub0r inner_normN; exact: lerD (lexx _) (ltW Gx).
have finite : rho G \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_rho _)).
  exact: le_lt_trans (measure_mono measure_rho G_b)
    (radon_compact_finite radon_rho (@euclidean_closed_metric_ball_compact R n 0 b)).
change (is_true (0 < upper_metric_density k nu a)%E).
case nonpositive: ((0 < upper_metric_density k nu a)%E); first done.
have upper_zero : (upper_metric_density k nu a <= 0)%E by rewrite leNgt nonpositive.
have zero : upper_metric_density k nu a = 0%E.
  apply/le_anti/andP; split; first exact: upper_zero.
  exact: (@metric_densities_nonnegative R X k nu a measure_nu).2.
pose half := fine (rho G)/2.
have mass0 : 0 < fine (rho G) by move: rho_G; rewrite -(fineK finite) lte_fin.
have half0 : 0 < half by rewrite /half divr_gt0 ?ltr0n.
have half_lt : half < fine (rho G).
  by rewrite /half ltr_pdivrMr ?ltr0n // -[fine (rho G) in ltLHS]mulr1 ltr_pM2l ?ltr1n.
have den0 := metric_ball_density_denominator_positive k b0.
pose error := half/(alpha*b^+k).
have error0 : 0 < error := divr_gt0 half0 den0.
have [t [t0 small]] := (@metric_upper_density_zero_iff_small R X k nu a measure_nu).1 zero error error0.
have /cvgryPgt /(_ (b/t)) [J _ beyond] := infinite.
have bound i : (J <= i)%N -> (varifold_weight (varifold_blowup V a (c i)) G <= half%:E)%E.
  move=> Ji.
  have x0 := c0 i.
  have b_small : 0 < b/c i < t.
    apply/andP; split; first by rewrite divr_gt0.
    have far : b/t < c i := beyond i Ji.
    move: far; rewrite (ltr_pdivrMr (c i) b t0).
    by rewrite (ltr_pdivrMr t b x0) [t*c i]mulrC.
  have sub : [set x : X | G (c i *: (x-a))] `<=` Dv `&`
        metric_closed_ball a (b/c i).
    move=> x Gx; split.
    - exists (c i); split; first exact: x0.
      change (N (c i *: (x-a)-v) < e).
      change (is_true (mdist v (c i *: (x-a) : X) < e)) in Gx.
      by move: Gx; rewrite inner_metric_distanceE -[v- _]opprB inner_normN.
    - have near := G_b _ Gx.
      change (is_true (mdist (0:X) (c i *: (x-a) : X) <= b)) in near.
      rewrite inner_metric_distanceE sub0r inner_normN inner_normZ (gtr0_norm x0) in near.
      change (is_true (mdist a x <= b/c i)).
      by rewrite inner_metric_distanceE -[a-x]opprB inner_normN ler_pdivlMr // mulrC.
  have volume := small _ b_small.
  have den_i := metric_ball_density_denominator_positive k (andP b_small).1.
  rewrite /metric_ball_density inver (gt_eqF den_i) (lee_pdivrMr _ _ den_i) -EFinM in volume.
  rewrite (@varifold_blowup_weight R n k V a (c i) G is_V x0).
  have pos : (0 <= ((c i)^+k)%:E)%E by rewrite lee_fin exprn_ge0 ?ltW.
  apply: le_trans (lee_wpmul2l pos (measure_mono measure_mu sub)) _.
  apply: le_trans (lee_wpmul2l pos volume) _.
  rewrite -EFinM lee_fin /error exprMn exprVn.
  have nonzero : (c i)^+k != 0 by rewrite gt_eqF ?exprn_gt0.
  have cancellation : (c i)^+k * (half/(alpha*b^+k)*(alpha*(b^+k*((c i)^+k)^-1))) =
      ((c i)^+k*((c i)^+k)^-1)*((half/(alpha*b^+k))*(alpha*b^+k)) by ring.
  by rewrite cancellation mulfV // mul1r divfK ?gt_eqF.
have eventually : (limn_einf (fun i => varifold_weight (varifold_blowup V a (c i)) G) <= half%:E)%E.
  apply: limn_einf_le_frequently=> j; exists (maxn j J); first exact: leq_maxl.
  exact: bound _ (leq_maxr _ _).
have too_small := le_trans (open_bound G open_G) eventually.
by move: too_small; rewrite -(fineK finite) lee_fin leNgt half_lt.
Qed.

End PlaneDirectionsInTangent.
