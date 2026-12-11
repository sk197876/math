(** Federer (1969), 5.2.8(1), pp. 543–544. In dimension one,
    each boundary sphere contributes the signed values at its two
    endpoints. The annular derivative integral subtracts the inner
    boundary contribution from the outer boundary contribution. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerNorm InnerMetric HilbertFormCompactness RealNormUP
  NormMetric NormClassOneUP SmoothCompactSet EuclideanOneCoordinate
  EuclideanOneNormDifferential EuclideanNormClosedBalls MetricClosedBalls
  EuclideanOneCompactPrimitiveIntegral EuclideanLebesgueDimensions
  ApproximateDifferentialAffine HausdorffMeasure RadialSphereIntegral RadialLineSphere
  MeasureSubsetIntegral SummableRealFunctionUP NestedSubsetIntegralDifference
  SubsetIntegralNullReplacement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ScalarLineAnnularBoundary.
Variable R : realType.
Local Notation X := (R_n R 1).
Local Notation ip := (@euclidean_inner_productP R 1).
Local Notation NX := (inner_norm ip).
Local Notation hNX := (inner_norm_real_norm ip).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation T := (real_norm_metric_space hNX).
Local Notation E := (@euclidean_one_embed R).
Local Notation e0 := (@coordinate_basis R 1 ord0).
Local Notation B := (fun r => @metric_closed_ball R T 0 r).
Local Notation S := (fun r => [set w : X | NX w = r]).
Local Notation mu := (@euclidean_lebesgue_measure R 1).
Local Notation hm := (euclidean_lebesgue_is_measure R 1).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) 0).
Variable f : X -> R.

(** Source for [scalar_line_boundary_integral]: Federer 5.2.8(1),
    p. 544, the boundary integrand is the scalar test multiplied by
    the coordinate of the outward unit normal. In dimension one the
    two normal coordinates are 1 and -1, with unit H^0 masses. *)
Theorem scalar_line_boundary_integral r :
  0 < r -> is_measure_subset_integral H (S r)
    (real_total_integrand (fun w => (NX w)^-1 * w ord0 * f w))
    (f (E r) - f (E (-r)))%:E.
Proof.
move=> hr.
pose flux w := (NX w)^-1 * w ord0 * f w.
have hCoord t : E t ord0 = t := @euclidean_one_embedK R t.
have hPos : flux (E r) = f (E r).
  by rewrite /flux euclidean_one_norm_coordinate hCoord (gtr0_norm hr)
    mulVf ?(gt_eqF hr) ?mul1r.
have hNeg : flux (E (-r)) = -f (E (-r)).
  by rewrite /flux euclidean_one_norm_coordinate hCoord normrN (gtr0_norm hr)
    mulrN mulVf ?(gt_eqF hr) ?mulN1r.
have hSphere := @radial_line_sphere_integral R flux r hr.
rewrite hPos hNeg in hSphere.
exact: ((@radial_sphere_integral_graph R 1 (real_total_integrand flux) r _).1 hSphere).
Qed.

Variable D : X -> Hom X R^o.
Variable C : smooth_compact_set hNX (fun _ => True).
Hypothesis hClass : is_norm_class_one_field NX NS (fun _ => True) f D.
Hypothesis hSupport : forall w, ~smooth_compact_carrier C w -> f w = 0.

(** Source for [scalar_line_ball_derivative_integral]: the
    single-ball boundary formula used in Federer 5.2.8(1), p. 544.
    In dimension one it is the difference of the two indefinite
    integrals, with the left endpoint restored by its null mass. *)
Theorem scalar_line_ball_derivative_integral r :
  0 < r -> is_measure_subset_integral mu (B r)
    (real_total_integrand (fun w => D w e0))
    (f (E r) - f (E (-r)))%:E.
Proof.
move=> hr.
pose L t := [set w : X | w ord0 <= t].
pose F := real_total_integrand (fun w => D w e0).
have hLeft t := @euclidean_one_compact_primitive_integral R f D C hClass hSupport t.
have hNegLe : -r <= r by lra.
have hNested : L (-r) `<=` L r by move=> w hw; exact: le_trans hw hNegLe.
have hI := @nested_subset_integral_finite_difference R X mu F (L (-r)) (L r)
  (f (E (-r))) (f (E r)) hm hNested (hLeft (-r)) (hLeft r).
apply: (@subset_integral_null_replacement R X mu F (L r `\` L (-r)) (B r)
  [set E (-r)] _ hm (@positive_euclidean_singleton_null R 0 (E (-r))) _ hI).
move=> w hNot.
have hBall : B r w <-> `|w ord0| <= r.
  rewrite (@euclidean_norm_closed_ballE R 1 0 r).
  change (NX (w - 0) <= r <-> `|w ord0| <= r).
  by rewrite subr0 euclidean_one_norm_coordinate.
rewrite hBall ler_norml.
change ((w ord0 <= r /\ ~ (w ord0 <= -r)) <-> (-r <= w ord0 <= r)).
split.
- move=> [hUpper hLower].
  have hLower' : -r < w ord0 by rewrite ltNge; apply/negP.
  by rewrite (ltW hLower') hUpper.
- move=> /andP [hLower hUpper]; split; first exact hUpper.
  move=> hLe; apply: hNot.
  have hEq : w ord0 = -r by apply/eqP; rewrite eq_le hLe hLower.
  change (w = E (-r)).
  have h := @euclidean_one_projectK R w.
  change (E (w ord0) = w) in h.
  by rewrite hEq in h; symmetry.
Qed.

(** Source for [scalar_line_annular_derivative_integral]: Federer
    5.2.8(1), p. 544, the difference between the actual fluxes on the
    two boundary spheres equals the derivative integral on the shell.
    The endpoints carry the outward orientation of their own ball. *)
Theorem scalar_line_annular_derivative_integral e rho :
  0 < e -> e < rho ->
  is_measure_subset_integral mu (B rho `\` B e)
    (real_total_integrand (fun w => D w e0))
    ((f (E rho) - f (E (-rho))) - (f (E e) - f (E (-e))))%:E.
Proof.
move=> he hRho.
have hNested : B e `<=` B rho by move=> w hw; exact: le_trans hw (ltW hRho).
exact: (@nested_subset_integral_finite_difference R X mu _ (B e) (B rho) _ _
  hm hNested (scalar_line_ball_derivative_integral he)
  (scalar_line_ball_derivative_integral (lt_trans he hRho))).
Qed.
End ScalarLineAnnularBoundary.
