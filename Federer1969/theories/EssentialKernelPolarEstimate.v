(** Federer (1969), 5.2.7, p. 542: the polar equality and the finite
    radial upper bound with the original sphere-integral coefficients. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormMetric NormClassOneUP EuclideanLebesgueDimensions
  EuclideanNormClosedBalls MetricClosedBalls SmoothCompactSet LocallyIntegrableVectorFieldUP
  LebesgueScalarMeasure HausdorffMeasure SphereConstantIntegral PolarUnitSphereFormula PolarUnitSphereIntegral
  RealPower RealPowerSuccessor RealPowerNaturalHausdorff RealExponentialSealed
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralUniqueness
  MeasureIntegralComparison MeasureIntegralGraphEquivalence PartialFunctionUP PartialFunctionBasic
  PartialZeroExtension PartialDensityProduct PartialExtendedOrderLoci SummableRealFunctionUP ExtendedRealOrderTopology
  EssentialHomogeneityUP EssentialKernelLocalIntegral EssentialKernelSphereProfileIntegral
  EssentialKernelSphereIntegralBound EssentialKernelRadialLogIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section KernelPolarEstimate.
Variable R:realType.
Variable m:nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation T := (real_norm_metric_space hN).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) (m-1)).
Local Notation S := ([set x:X|N x = 1]).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation hL := (lebesgue_scalar_is_measure R).
Local Notation punctured := (fun x:X=>is_true (x!=0)).
Local Notation radial := ([set r:R|0<r]).
Variable V:lmodType R.
Variable NV:V->R.
Hypothesis hNV:is_real_norm NV.
Variable degree:R.
Variables K P Q:X->V.

(** Source for [essential_kernel_polar_estimate]: Federer 5.2.7,
    p. 542, the displayed estimate from the polar formula of 3.2.13.
    The actual ball norm integral equals the iterated integral and
    is at most the finite scalar integral of the weighted logarithm.
    Both coefficients are the original integrals on the sphere. *)
Theorem essential_kernel_polar_estimate radius :
  (0<m)%N -> 0<m%:R+degree -> 0<radius -> norm_class_zero N NV punctured K ->
  kernel_logarithmic_polynomial degree P -> kernel_positively_homogeneous degree Q ->
  (forall x,x!=0 -> K x=RealExponential.logarithm (N x)*:P x+Q x) ->
  let A := @metric_closed_ball R T 0 radius in
  let F x := if pselect (A x) then NV (K x) else 0 in
  exists beta gamma a b:R,
    is_measure_subset_integral H S (real_total_integrand (fun x=>NV (P x))) beta%:E /\
    is_measure_subset_integral H S (real_total_integrand (fun x=>NV (Q x))) gamma%:E /\
    is_measure_integral mu (real_total_integrand F) a%:E /\
    is_measure_subset_integral L radial (weighted_unit_sphere_integral (real_total_integrand F)) a%:E /\
    is_measure_integral L (real_total_integrand (kernel_radial_log_integrand (m%:R+degree) radius beta gamma)) b%:E /\
    a<=b.
Proof.
move=>hDim hDegree hRadius hC hP hQ hK A F.
have hEssential : @is_essentially_homogeneous_kernel R X V N degree K.
  by exists P,Q.
have hLocal := @essential_kernel_compact_norm_integral R m V NV hNV degree K hDim hDegree hC hEssential.
pose C := @Build_smooth_compact_set R X N hN setT A (fun _ _=>Logic.I)
  (@euclidean_norm_closed_ball_compact R m 0 radius).
have [a ha] := locally_integrable_vector_compact_norm hLocal C.
have [c [hc hPola]] := @polar_unit_sphere_integral_formula R m F hDim (ex_intro _ a%:E ha).
have hEq := measure_integral_unique hc ha.
rewrite hEq in hPola.
have [beta [gamma [hBeta hGamma]]] := @essential_kernel_sphere_profile_coefficients R m V NV hNV
  K P Q degree hDim hC hP hK.
pose J := kernel_radial_log_integrand (m%:R+degree) radius beta gamma.
have [b hb] := @essential_kernel_radial_log_integral R (m%:R+degree) radius beta gamma hDegree hRadius.
exists beta,gamma,a,b; split; first exact hBeta.
split; first exact hGamma.
split; first exact ha.
split; first exact hPola.
split; first exact hb.
pose O := partial_function_zero_extension (0%E:extended_real_line R) radial
  (weighted_unit_sphere_integral (real_total_integrand F)).
have hSliceNorm r u : 0<r -> S u -> N (r*:u)=r.
  move=>hr hu; change (N u = 1) in hu.
  by rewrite (real_seminorm_scale hN.1) (gtr0_norm hr) hu mulr1.
have hSliceBall r u (hr:0<r) (hu:S u) : A (r*:u) <-> r<=radius.
  change (@metric_closed_ball R T 0 radius (r*:u) <-> r<=radius).
  rewrite (@euclidean_norm_closed_ballE R m 0 radius).
  change (N ((r*:u)-0)<=radius <-> r<=radius).
  by rewrite subr0 (hSliceNorm r u hr hu).
have hWeight r z : partial_function_graph (unit_sphere_dilation_integral (real_total_integrand F)) r z%:E ->
    partial_function_graph (weighted_unit_sphere_integral (real_total_integrand F)) r (z*r^+(m-1))%:E.
  move=>hz; apply/partial_density_product_graph.
  exists z%:E,(r^+(m-1))%:E; split; first exact hz.
  split; first reflexivity.
  by rewrite EFinM.
have hDom : measure_almost_everywhere L (partial_extended_le_locus O (real_total_integrand J)).
  apply: (@measure_almost_everywhere_mono R R L hL setT _ _ (measure_almost_everywhere_true hL))=>r _.
  case: (ltP 0 r)=>hr.
  - case: (leP r radius)=>hR.
    + have [z hz] := @essential_kernel_sphere_dilate_integral R m V NV hNV K r hDim hr hC.
      have hBound := @essential_kernel_sphere_integral_bound R m V NV hNV degree K P Q
        r beta gamma z hr hP hQ hK hBeta hGamma hz.
      have hSphereGraph : partial_function_graph (unit_sphere_dilation_integral (real_total_integrand F)) r z%:E.
        apply/unit_sphere_dilation_integral_graph.
        apply: (measure_integral_graph_equivalent _ hz)=>u y.
        rewrite !partial_function_zero_extension_graph.
        have hFx : S u -> F (r*:u)=NV (K (r*:u)).
          move=>hu; have hAu := (hSliceBall r u hr hu).2 hR.
          rewrite /F; by case: (pselect (A (r*:u)))=>// hn; contradiction.
        split=>[[[hu hy]|hOff]|[[hu hy]|hOff]]; try by right.
        * left; split=>//.
          change (partial_function_graph (real_total_integrand F) (r*:u) y).
          move/real_total_integrand_graph: hy=>hy.
          by rewrite real_total_integrand_graph (hFx hu).
        * left; split=>//.
          change (partial_function_graph (real_total_integrand F) (r*:u) y) in hy.
          apply/real_total_integrand_graph.
          by move:hy; rewrite real_total_integrand_graph (hFx hu).
      exists (z*r^+(m-1))%:E,(J r)%:E; split.
      * rewrite /O partial_function_zero_extension_graph.
        left; split; first exact hr.
        exact: hWeight r z hSphereGraph.
      * split; first by apply/real_total_integrand_graph.
        rewrite lee_fin /J /kernel_radial_log_integrand hr hR /=.
        have hDim1 : (1<=m)%N := hDim.
        have hCast : ((m-1)%N)%:R = (m%:R-1:R) by rewrite natrB.
        have hPowers : real_power r degree*r^+(m-1)=real_power r (m%:R+degree-1).
          rewrite -(@real_power_natural_exponent R r (m-1)%N (ltW hr))
            -real_power_add_exponents_positive // hCast.
          congr (real_power _ _); ring.
        have hNonnegative : 0<=r^+(m-1) := exprn_ge0 _ (ltW hr).
        have hScaled : z*r^+(m-1) <=
          (real_power r degree*(`|RealExponential.logarithm r|*beta+gamma))*r^+(m-1) :=
          ler_wpM2r hNonnegative hBound.
        have hEqValue : real_power r degree*(`|RealExponential.logarithm r|*beta+gamma)*r^+(m-1) =
          (real_power r degree*r^+(m-1))*(beta*`|RealExponential.logarithm r|+gamma) by ring.
        by rewrite hEqValue hPowers in hScaled.
    + have hFx u : S u -> F (r*:u)=0.
        move=>hu; have hNo : ~A (r*:u) by move=>hx; move: ((hSliceBall r u hr hu).1 hx); rewrite (lt_geF hR).
        rewrite /F; by case: (pselect (A (r*:u)))=>// hy; contradiction.
      have hZero := @sphere_constant_subset_integral R m (m-1) 1 0 (fun u=>F (r*:u)) (lexx 0) hFx.
      rewrite mul0e in hZero.
      have hGraph : partial_function_graph (unit_sphere_dilation_integral (real_total_integrand F)) r 0%E.
        apply/unit_sphere_dilation_integral_graph.
        apply: (measure_integral_graph_equivalent _ hZero)=>u y.
        rewrite !partial_function_zero_extension_graph; reflexivity.
      exists 0%E,(J r)%:E; split.
      * rewrite /O partial_function_zero_extension_graph.
        left; split; first exact hr.
        have h := hWeight r 0 hGraph; by rewrite mul0r in h.
      * split; first by apply/real_total_integrand_graph.
        by rewrite /J /kernel_radial_log_integrand hr (lt_geF hR) /= lee_fin.
  - exists 0%E,(J r)%:E; split.
    + rewrite /O partial_function_zero_extension_graph.
      right; split; last reflexivity.
      change (~ is_true (0<r)); by rewrite ltNge hr.
    + split; first by apply/real_total_integrand_graph.
      by rewrite /J /kernel_radial_log_integrand ltNge hr /= lee_fin.
have hLe := @measure_integral_monotone R R L hL O (real_total_integrand J) a%:E b%:E hPola hb hDom.
by rewrite lee_fin in hLe.
Qed.
End KernelPolarEstimate.
