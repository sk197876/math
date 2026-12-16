(** Santilli (2019), Remark 3.16, p. 1030. If the
    Hausdorff-measure approximate tangent is the plane T, the
    first-order normal tails vanish. Use the compact-direction
    conclusion of Federer 3.2.16. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets functions
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanClosedSupportTubeNorm
  InnerNorm InnerMetric HilbertFormCompactness InnerNormalization RealNormUP NormMetric NormMetricContinuity
  EuclideanDistributionMeasureContext RectangularEuclideanContinuity RealMetricBackground CountableOrderIntervals Hom Bilinear
  ModuleQuotient GrassmannSubspaces SubspaceCarrier UnitSphereSpace MetricClosedBalls HausdorffMeasure MeasureUP MeasureBasic
  MeasureRestriction MetricDensities MetricDensityZero MetricDensityNumericalBounds EuclideanBallVolume
  MeasureApproximateTangentUP CompactNontangentDirections.
From Allard Require Import AllardGrassmann AllardGrassmannSubspaces AllardOrthogonalProjectors AllardOrthogonalComplement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximateTangentNormalTails.
Variables (R : realType) (n m : nat) (T : projection_grassmann R n m).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation Y := (real_norm_metric_space hN).
Local Notation H := (@hausdorff_measure R X m).
Local Notation S := (set_val T : Hom E E).
Local Notation Q := (orthogonal_projector_perp S).
Local Notation P := (grassmann_val (orthogonal_projector_image (projection_grassmannP T))).
Variable A : set X.
Local Notation mu := (measure_restrict H A).
Local Notation B t := (@metric_closed_ball R X (0:X) t).
Local Notation area := (@euclidean_unit_ball_volume R m).

Theorem santilli_3_16_normal_tails_of_tangent :
  measure_approximate_tangent_cone hN mu m (0:X) = [set v : X | P v] ->
  forall e eta : R, 0 < e -> 0 < eta -> exists d : R, 0 < d /\
    forall r, 0 < r < d -> (H (A `&` (B r `&` [set z | (e*r < N (Q z))%R])) <= (eta*r^+m)%:E)%E.
Proof.
move=> tangent e eta e0 eta0.
have measure_H := @hausdorff_measure_is_measure R X m.
have measure_mu := measure_restrict_is_measure measure_H A.
pose K := [set v : X | N v = 1 /\ e <= N (Q v)].
have continuous_Q : continuous (fun v : X => (Q v : X)) :=
  @rectangular_euclidean_linear_continuous R n n (hom_as_linear Q).
have continuous_norm : continuous (fun v : X => (N v : real_line_metric R)).
  move=> v; exact: (continuous_comp (@euclidean_distribution_inner_to_norm R n v)
    (@real_norm_metric_norm_continuous R E N hN (v:Y))).
have closed_cap : closed [set v : X | e <= N (Q v)].
  apply: (@preimage_closed X (real_line_metric R) (fun v : X => (N (Q v) : real_line_metric R)) [set y | e <= y]).
  - move=> v _; exact: (continuous_comp (continuous_Q v) (continuous_norm (Q v))).
  exact: (@order_closed_upper_ray_closed _ [the orderTopologicalType _ of R^o] e).
have compact_K : @compact Y K.
  apply: (@inner_norm_compact_topology_iff R E _ IP K).1.
  exact: compact_closedI (@euclidean_unit_sphere_compact R n) closed_cap.
have off v : K v -> ~measure_approximate_tangent_cone hN mu m 0 v.
  move=> [_ large]; rewrite tangent=> on_plane.
  have [w eq] := (orthogonal_projector_imageE (projection_grassmannP T) v).1 on_plane.
  by move: large; rewrite -eq orthogonal_projector_perpE (orthogonal_projector_idempotent (projection_grassmannP T))
    subrr inner_norm0 leNgt e0.
pose F := @positive_directional_hull R E (0:X) K.
have zero := @compact_nontangent_direction_hull_zero_density R E N hN mu m 0 K measure_mu compact_K off.
have measure_F := measure_restrict_is_measure measure_mu F.
have upper_zero := (@metric_density_zero_iff_upper_zero R Y m _ 0 measure_F).1 zero.
have area0 := (@euclidean_unit_ball_volumeE R m).2.
have bound0 : 0 < eta/area := divr_gt0 eta0 area0.
have [d [d0 bounds]] := ((@metric_upper_density_zero_iff_small R Y m _ 0 measure_F).1 upper_zero)
  (eta/area) bound0.
exists d; split; first exact d0.
move=> r /[dup] near /andP[r0 _].
have mass := @metric_ball_density_value_bound R Y m (measure_restrict mu F) 0 r _ r0 (bounds r near).
have regroup : eta/area*(area*r^+m) = eta*r^+m.
  by rewrite mulrA divfK ?gt_eqF.
rewrite regroup /measure_restrict in mass.
apply: le_trans _ mass.
apply: (@measure_mono R X H measure_H).
move=> z [Az [Bz large]]; split; first exact Az.
have z_r : N z <= r by move: Bz; rewrite /metric_closed_ball /mkset inner_metric_distanceE sub0r inner_normN.
split; last by move: Bz; rewrite /metric_closed_ball /mkset inner_metric_distanceE real_norm_metric_distanceE.
have z0 : z != 0.
  apply/eqP=> eq.
  change (is_true (e*r < N (Q z))) in large.
  move: large; rewrite eq (lin0 (hom_linear Q)) inner_norm0 ltNge.
  by rewrite (mulr_ge0 (ltW e0) (ltW r0)).
have nz0 : 0 < N z by rewrite inner_norm_gt0.
pose v := inner_normalize IP z.
exists (N z),v; split; first exact nz0.
split; last by rewrite add0r /v inner_normalizeK.
split; first exact: inner_normalize_norm.
have cap : e*N z <= N (Q z) := le_trans (ler_wpM2l (ltW e0) z_r) (ltW large).
have ni0 : 0 < (N z)^-1 by rewrite invr_gt0.
rewrite /v /inner_normalize (linZ (hom_linear Q)) inner_normZ (gtr0_norm ni0).
by rewrite mulrC ler_pdivlMr.
Qed.

End ApproximateTangentNormalTails.
