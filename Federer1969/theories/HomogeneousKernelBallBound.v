(** Federer (1969), 5.2.8(2), pp. 542–543. A positively
    homogeneous kernel of degree greater than minus the ambient
    dimension has the printed radial bound on its ball norm integral. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  NormClassOneUP EuclideanLebesgueDimensions MetricClosedBalls
  LebesgueScalarMeasure HausdorffMeasure SphereConstantIntegral
  RealPower RealPowerRadialIntegral RealExponentialSealed MeasureIntegralUP
  MeasureSubsetIntegral
  MeasureIntegralUniqueness PartialFunctionBasic SummableRealFunctionUP
  SummableRealArithmetic EssentialHomogeneityUP EssentialKernelRadialLogIntegral
  EssentialKernelPolarEstimate.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HomogeneousKernelBallBound.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation T := (real_norm_metric_space hN).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) (m-1)).
Local Notation S := ([set x : X | N x = 1]).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Variable K : X -> V.

(** Source for [homogeneous_kernel_ball_norm_bound]: Federer
    5.2.8(2), p. 543. In the polar estimate of 5.2.7 the
    logarithmic coefficient is zero. Integration of the remaining
    power gives the sphere norm integral times the printed factor. *)
Theorem homogeneous_kernel_ball_norm_bound degree radius :
  (0 < m)%N -> 0 < m%:R + degree -> 0 < radius ->
  norm_class_zero N NV (fun x : X => is_true (x != 0)) K ->
  kernel_positively_homogeneous degree K ->
  exists gamma a : R,
    is_measure_subset_integral H S
      (real_total_integrand (fun x => NV (K x))) gamma%:E /\
    is_measure_integral mu (real_total_integrand
      (fun x => if pselect (@metric_closed_ball R T 0 radius x)
                then NV (K x) else 0)) a%:E /\
    a <= gamma * (real_power radius (m%:R + degree) / (m%:R + degree)).
Proof.
move=> hDim hDegree hRadius hContinuous hHomogeneous.
pose P := (fun _ : X => (0 : V)).
have hP : kernel_logarithmic_polynomial degree P by left.
have hK x : x != 0 -> K x = RealExponential.logarithm (N x) *: P x + K x.
  by move=> _; rewrite /P scaler0 add0r.
have [beta [gamma [a [b [hBeta [hGamma [ha [_ [hb hBound]]]]]]]]] :=
  @essential_kernel_polar_estimate R m V NV hNV degree K P K radius
    hDim hDegree hRadius hContinuous hP hHomogeneous hK.
have hZero := @sphere_constant_subset_integral R m (m-1) 1 0
  (fun x => NV (P x)) (lexx 0) (fun _ _ => real_seminorm_zero hNV.1).
rewrite mul0e in hZero.
have [= hBeta0] := measure_integral_unique hBeta hZero.
subst beta.
have hPower := @positive_radius_power_integral R (m%:R+degree) radius
  hDegree hRadius.
have hScaled := @real_total_integral_scale R R (@lebesgue_scalar_measure R)
  (lebesgue_scalar_is_measure R) _ _ gamma hPower.
have hIntegrand : (fun r =>
    gamma * positive_radius_power (m%:R+degree) radius r) =
    kernel_radial_log_integrand (m%:R+degree) radius 0 gamma.
  apply: funext=> r.
  rewrite /positive_radius_power /kernel_radial_log_integrand.
  case: ifP=> _; last by rewrite mulr0.
  by rewrite mul0r add0r mulrC.
rewrite hIntegrand in hScaled.
have [= hValue] := measure_integral_unique hb hScaled.
exists gamma, a; split; first exact hGamma.
split; first exact ha.
move: hBound; by rewrite hValue [(_ ^-1 * _)]mulrC.
Qed.
End HomogeneousKernelBallBound.
