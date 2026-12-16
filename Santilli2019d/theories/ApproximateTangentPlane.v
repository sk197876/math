(** Santilli (2019), Theorem 3.14, p. 1030. The defining
    cylinder bound gives positive directional density for each
    vector in the plane of the polynomial model. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric InnerProductLaws HilbertFormCompactness
  RealNormUP NormMetric GrassmannSubspaces ModuleQuotient SubspaceCarrier FiniteCoordinates
  EuclideanBallVolume MetricClosedBalls HausdorffMeasure PositiveRadiusLowerApproximation
  MeasureBasic MeasureRestriction MetricDensities MeasureApproximateTangentUP
  MeasureApproximateTangentCriterion.
From Allard Require Import AllardGrassmann AllardGrassmannSubspaces AllardOrthogonalComplement.
From Santilli2019d Require Import ApproximateSetDifferentiability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximateTangentPlane.
Variables (R : realType) (n m : nat) (T : projection_grassmann R n m).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation N := (inner_norm IP).
Local Notation X := (inner_metric_space IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation H := (@hausdorff_measure R X m).
Local Notation S := (set_val T : Hom E E).
Local Notation Q := (orthogonal_projector_perp S).
Local Notation hS := (projection_grassmannP T).
Local Notation P := (grassmann_val (orthogonal_projector_image hS)).
Local Notation C := (@santilli_3_8_cylinder R n m T).
Local Notation B := (@metric_closed_ball R X (0:X)).
Variables (A : set X).

Theorem santilli_3_14_plane_in_approximate_tangent :
  @santilli_3_8_cylinder_mass R n m T A ->
  P `<=` measure_approximate_tangent_cone hN (measure_restrict H A) m 0.
Proof.
move=> mass v Pv.
have measure_H := @hausdorff_measure_is_measure R X m.
have measure_A := measure_restrict_is_measure measure_H A.
apply: (@measure_approximate_tangent_directional_criterion R E N hN _ m 0 v measure_A).2.
move=> e e0.
pose c := (2*(1+N v))^-1.
have Nv0 := inner_norm_nonnegative IP v.
have den_c0 : 0 < 2*(1+N v) by lra.
have c0 : 0 < c by rewrite /c invr_gt0.
have c_norm : c*N v <= 1/2.
  rewrite /c mulrC ler_pdivrMr //.
  have identity : (1/2:R)*(2*(1+N v)) = 1+N v by field.
  by rewrite identity lerDr ler01.
pose d := Num.min (1/8:R) (c*e/4).
have d0 : 0 < d by rewrite /d lt_min !divr_gt0 ?mulr_gt0 ?ltr0n.
have small_d : d <= 1/8 by rewrite /d ge_min lexx.
have direction_d : d <= c*e/4 by rewrite /d ge_min lexx orbT.
have [rho [eta [rho0 [eta0 cylinder_mass]]]] := mass d d0.
pose omega := euclidean_unit_ball_volume R m.
have omega0 : 0 < omega := (euclidean_unit_ball_volumeE R m).2.
pose D := approximate_direction_cone N (0:E) v e.
have positive : (0 < (eta/omega)%:E)%E by rewrite lte_fin divr_gt0.
apply: (lt_le_trans positive); apply: le_trans (metric_densities_ordered m _ _).
apply: (@positive_radius_lower_eventual_bound R _ _ rho rho0).
move=> r /andP[r0 r_rho].
pose b := (c*r) *: v.
have cr0 := mulr_gt0 c0 r0.
have norm_b : N b <= r/2.
  rewrite /b inner_normZ (gtr0_norm cr0).
  have scale := ler_wpM2r (ltW r0) c_norm.
  have half : (1/2:R)*r = r/2 by ring.
  by rewrite half in scale; rewrite mulrAC.
have plane_b : P b.
  apply/(orthogonal_projector_imageE hS b).
  have [v' image] := (orthogonal_projector_imageE hS v).1 Pv.
  exists ((c*r) *: v').
  by rewrite (linZ (hom_linear S)) image.
have ball_b : B r b.
  change (is_true (mdist (0:X) (b:X) <= r)).
  rewrite inner_metric_distanceE sub0r inner_normN.
  have half_le : r/2 <= r by lra.
  exact: le_trans norm_b half_le.
have range_r : 0 <= r <= rho by rewrite (ltW r0) (ltW r_rho).
have lower := cylinder_mass r b range_r plane_b ball_b.
have domain : C (b:X) (d*r) (d*r) `&` A `<=` A `&` (D `&` B r).
  move=> x [[first last] Ax].
  change (is_true (N (S (x-b)) < d*r)) in first.
  change (is_true (N (Q (x-b)) < d*r)) in last.
  have near : N (x-b) < 2*d*r.
    have triangle := inner_norm_triangle IP (S (x-b)) (Q (x-b)).
    rewrite -(orthogonal_projector_perp_decomposition S (x-b)) in triangle.
    have bounds := ltrD first last.
    have sum : d*r+d*r = 2*d*r by ring.
    by apply: le_lt_trans triangle _; rewrite -sum.
  split; first exact Ax.
  split.
  - exists (c*r)^-1; split; first by rewrite invr_gt0.
    have dilation : (c*r)^-1 *: (x-0)-v = (c*r)^-1 *: (x-b).
      by rewrite subr0 scalerBr /b scalerA mulVf ?gt_eqF // scale1r.
    have inv_cr0 : 0 < (c*r)^-1 by rewrite invr_gt0.
    rewrite dilation inner_normZ (gtr0_norm inv_cr0) mulrC ltr_pdivrMr //.
    have de : 2*d < c*e by have := mulr_gt0 c0 e0; lra.
    have scaled : 2*d*r < (c*e)*r by rewrite (ltr_pM2r r0).
    apply: lt_trans near _.
    by rewrite [e*(c*r)]mulrA [e*c]mulrC.
  change (is_true (mdist (0:X) x <= r)); rewrite inner_metric_distanceE sub0r inner_normN.
  have triangle := inner_norm_triangle IP (x-b) b.
  rewrite subrK in triangle.
  have close := le_lt_trans triangle (ltr_leD near norm_b).
  have sum_le : 2*d*r+r/2 <= r.
    have coeff : 2*d <= 1/4 by lra.
    have bound := ler_wpM2r (ltW r0) coeff.
    lra.
  exact: ltW (lt_le_trans close sum_le).
have upper := measure_mono measure_H domain.
have norm0 := mulr_gt0 omega0 (exprn_gt0 m r0).
rewrite /metric_ball_density /measure_restrict -/omega inver ?gt_eqF //.
rewrite (lee_pdivlMr _ _ norm0) -EFinM.
have cancel_omega : (eta/omega)*(omega*r^+m) = eta*r^+m.
  by rewrite mulrA divfK // gt_eqF.
rewrite cancel_omega.
exact: le_trans lower upper.
Qed.

End ApproximateTangentPlane.
