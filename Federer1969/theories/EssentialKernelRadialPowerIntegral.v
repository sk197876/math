(** Federer (1969), 5.2.7, p. 542: use the polar formula of
    3.2.13 to integrate powers on a punctured ball. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric NormMetricContinuity RealMetricBackground
  NormBoundedLinearTopology EuclideanNormClosedBalls MetricClosedBalls EssentialKernelHigherDilation
  RealPower RealPowerNaturalHausdorff RealPowerSuccessor RealPowerRadialIntegral
  EssentialKernelPowerMeasurability EuclideanLebesgueDimensions EuclideanBallVolume
  EuclideanDistributionMeasureContext HausdorffMeasure HausdorffUnitSphereMass
  SphereConstantIntegral PolarUnitSphereFormula PolarUnitSphereIntegral LebesgueScalarMeasure
  MeasureUP MeasureFiniteClosure MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureNonnegativeIntegral
  MeasureIntegralGraphEquivalence MeasureIntegralUniqueness MeasureSubsetIntegral MeasurableFunctionUP
  EssentialKernelRealCutoffMeasurable MeasurableGraphEquivalence PartialExtendedOrderLoci
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition PartialZeroExtension
  PartialDensityProduct SummableRealFunctionUP SummableRealArithmetic TopologicalBorel
  ExtendedRealOrderTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RadialPowerIntegral.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation hInner := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hInner).
Local Notation hN := (inner_norm_real_norm hInner).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation H := (@hausdorff_measure R (inner_metric_space hInner) (m-1)).
Local Notation S := ([set x:X|N x = 1]).

(** Source for [essential_kernel_ball_power_integrand]: Federer 5.2.7,
    p. 542, the punctured ball over which the kernel norm is integrated.
    Only the positive radii at most the stated radius contribute. *)
Definition essential_kernel_ball_power_integrand (p radius : R) (x : X) : R :=
  if (0 < N x <= radius) then real_power (N x) p else 0.

(** Source for [essential_kernel_ball_power_measurable]: Federer 5.2.7,
    p. 542, measurability of the positive-radius majorant of the
    actual kernel norm. The original Lebesgue measure is used. *)
Lemma essential_kernel_ball_power_measurable (p radius : R) :
  is_measure_measurable_function mu (real_total_integrand (essential_kernel_ball_power_integrand p radius)).
Proof.
pose M := real_norm_metric_space hN.
pose A : set M := [set x|0<N x<=radius].
have hSmall : @closed M [set x | N x <= radius].
  have hBall : @metric_closed_ball R M 0 radius = [set x:M|N x<=radius].
    rewrite (@euclidean_norm_closed_ballE R m 0 radius).
    apply: funext=>x; apply: propext.
    change (N (x-0)<=radius <-> N x<=radius).
    by rewrite subr0.
  by rewrite -hBall; exact: metric_closed_ball_closed.
have hPos : @open M [set x | 0<N x].
  have hE : [set x:M|0<N x] = [set x:M|x!=0].
    apply: funext=>x; apply: propext.
    change (0<N x <-> x!=0).
    by rewrite (@real_norm_positive R X N hN.1 hN.2).
  rewrite hE openE => x hx.
  exact: (proj1 (@norm_domain_interior_neighbourhood R X N hN _ x)
      (@essential_kernel_punctured_interior R X N hN x hx)).
have hAeq : A = [set x:M | 0<N x] `&` [set x:M | N x<=radius].
  apply: funext=>x; apply: propext.
  change (is_true ((0<N x)&&(N x<=radius)) <-> (0<N x /\ N x<=radius)).
  split; first by move=>/andP h.
  by move=>h; apply/andP.
have hA : measure_measurable mu A.
  rewrite hAeq.
  apply: (@measure_measurable_intersection R X mu hm).
  - exact: (@euclidean_distribution_measure_open R m _ hPos).
  - exact: (@euclidean_distribution_measure_borel R m _ (closed_borel_set hSmall)).
have hPower := @essential_kernel_radial_power_measurable R m p.
have hCut := @kernel_real_cutoff_measurable R X mu hm A (fun x=>real_power (N x) p) hA hPower.
apply: (measurable_function_graph_equivalent _ hCut)=>x z.
rewrite !real_total_integrand_graph.
case: (pselect (A x))=>hx.
- change (is_true (0<N x<=radius)) in hx.
  by rewrite /essential_kernel_ball_power_integrand hx.
- case hP : (0<N x<=radius); last by rewrite /essential_kernel_ball_power_integrand hP.
  by exfalso; apply: hx.
Qed.

(** Source for [essential_kernel_ball_power_sphere_value]: Federer
    5.2.7, p. 542. At radius r the power is constant on the sphere,
    so the spherical integral multiplies that scalar by the measure
    of the unit sphere and the radial Jacobian r^(m-1). *)
Lemma essential_kernel_ball_power_sphere_value p radius (r : R) :
  0<r ->
  partial_function_graph (weighted_unit_sphere_integral
    (real_total_integrand (essential_kernel_ball_power_integrand p radius))) r
    (((if r<=radius then real_power r p else 0) * r^+(m-1))%:E * H S)%E.
Proof.
move=>hr.
pose g:=essential_kernel_ball_power_integrand p radius.
pose c:=if r<=radius then real_power r p else 0.
have hc : 0<=c by rewrite /c; case: ifP =>_; [exact: real_power_nonnegative | exact: lexx].
have he x : N x = 1 -> g (r *: x) = c.
  by move=>hx; rewrite /g /essential_kernel_ball_power_integrand (real_seminorm_scale hN.1)
    (gtr0_norm hr) hx mulr1 hr.
have hI := @sphere_constant_subset_integral R m (m-1) 1 c (fun x=>g (r*:x)) hc he.
have hInner : partial_function_graph (unit_sphere_dilation_integral (real_total_integrand g)) r (c%:E*H S)%E.
  apply/unit_sphere_dilation_integral_graph.
  apply: (measure_integral_graph_equivalent _ hI)=>x z.
  rewrite !partial_function_zero_extension_graph.
  reflexivity.
apply/partial_density_product_graph.
exists (c%:E*H S)%E, (r^+(m-1))%:E.
split; first exact hInner.
split; first reflexivity.
by rewrite muleAC -EFinM.
Qed.

(** Source for [essential_kernel_ball_power_integral]: Federer 5.2.7,
    p. 542. Positive radius powers with real exponent p>-m have a
    finite integral on a bounded ball. Use the actual polar formula
    from 3.2.13 and the real power integral at zero from 2.10.27. *)
Theorem essential_kernel_ball_power_integral (p radius : R) :
  (0<m)%N -> 0< m%:R+p -> 0<radius ->
  is_measure_integral mu (real_total_integrand (essential_kernel_ball_power_integrand p radius))
    ((m%:R*euclidean_unit_ball_volume R m)*((m%:R+p)^-1*real_power radius (m%:R+p)))%:E.
Proof.
move=>hDim hPower hRadius.
pose g:=essential_kernel_ball_power_integrand p radius.
have hMeas:=essential_kernel_ball_power_measurable p radius.
have hPos:measure_almost_everywhere mu (partial_extended_nonnegative_locus (real_total_integrand g)).
  apply: (measure_almost_everywhere_mono hm _ (measure_almost_everywhere_true hm))=> x _.
  exists (g x)%:E; split; first by rewrite real_total_integrand_graph.
  rewrite lee_fin /g /essential_kernel_ball_power_integrand; case: ifP=>_;
    [exact: real_power_nonnegative | exact: lexx].
have [a [ha hOuter]] := @polar_unit_sphere_integral_formula R m g hDim
  (nonnegative_measurable_function_integrable hm hMeas hPos).
pose scalar:=m%:R*euclidean_unit_ball_volume R m.
pose radial:=positive_radius_power (m%:R+p) radius.
have hRadial:=@positive_radius_power_integral R (m%:R+p) radius hPower hRadius.
have hIntegral:=@real_total_integral_scale R R (@lebesgue_scalar_measure R)
  (lebesgue_scalar_is_measure R) radial _ scalar hRadial.
have hMatch: is_measure_integral (@lebesgue_scalar_measure R)
    (partial_function_zero_extension (0%E : extended_real_line R) [set r:R|0<r]
      (weighted_unit_sphere_integral (real_total_integrand g)))
    ((m%:R*euclidean_unit_ball_volume R m)*((m%:R+p)^-1*real_power radius (m%:R+p)))%:E.
  apply: (measure_integral_graph_equivalent _ hIntegral)=> r z.
  rewrite partial_function_zero_extension_graph real_total_integrand_graph.
  case: (ltP 0 r)=> hr.
  + have hGraph := essential_kernel_ball_power_sphere_value p radius hr.
    rewrite (@hausdorff_unit_sphere_mass R m hDim) -EFinM in hGraph.
    have hDim1 : (1<=m)%N := hDim.
    have hCast : ((m-1)%N)%:R = (m%:R-1:R) by rewrite natrB.
    have hE : real_power r p * r^+(m-1) = real_power r (m%:R+p-1).
      rewrite -(@real_power_natural_exponent R r (m-1)%N (ltW hr))
        -real_power_add_exponents_positive // hCast.
      congr (real_power _ _); ring.
    have hV : (((if r<=radius then real_power r p else 0) * r^+(m-1))*scalar)
        = scalar*radial r.
      rewrite /radial /positive_radius_power hr.
      by case:(r<=radius); rewrite ?mul0r ?mulr0 // hE mulrC.
    change (partial_function_graph (weighted_unit_sphere_integral (real_total_integrand g)) r
      ((((if r<=radius then real_power r p else 0) * r^+(m-1))*scalar)%:E)) in hGraph.
    rewrite hV in hGraph.
    split.
    * move=>he; left; split=>//; by rewrite -he.
    * move=>[[hR hZ]|[hn hZ]]; last by exfalso; exact: hn hr.
      exact: (partial_function_single_valued hGraph hZ).
  + have hZero : radial r = 0 by rewrite /radial /positive_radius_power ltNge hr.
    rewrite hZero mulr0.
    split.
    * move=>he; right; split; last exact: esym he.
      change (~ is_true (0<r)); by rewrite ltNge hr.
    * move=>[[hR _]|[_ he]]; last exact: esym he.
      change (is_true (0<r)) in hR; by rewrite ltNge hr in hR.
have hV:=measure_integral_unique hOuter hMatch.
by rewrite -hV.
Qed.
End RadialPowerIntegral.
