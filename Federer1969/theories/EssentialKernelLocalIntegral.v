(** Federer (1969), 5.2.7, p. 542: the norm of an essentially
    homogeneous kernel of degree greater than -m is locally summable. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormMetric NormClassOneUP
  RealExponentialSealed RealPower RealPowerSuccessor EssentialHomogeneityUP
  EssentialKernelRadialBounds EssentialKernelUnitBounds EssentialKernelMeasurability
  EssentialKernelRadialPowerIntegral ApproximateDifferentialAffine
  EuclideanLebesgueDimensions EuclideanCompactLebesgueData EuclideanBallVolume
  NormClassZeroWhole NormCompactFunctionBound SmoothCompactSet
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP MeasurableGraphEquivalence
  PartialFunctionUP PartialFunctionBasic PartialAbsolutePartsGraph PartialExtendedOrderLoci
  EssentialKernelRealCutoffMeasurable MeasureIntegralUP MeasureIntegralComparison MeasureAbsoluteSummability
  LocallyIntegrableVectorFieldUP TotalVectorNormIntegrability SummableRealFunctionUP SummableRealArithmetic
  ExtendedRealOrderTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EssentialLocalIntegral.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation M := (real_norm_metric_space hN).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Variable degree : R.
Variable K : X -> V.
Local Notation punctured := (fun x:X=>is_true (x != 0)).

(** Source for [essential_kernel_bounded_restriction_norm_integral]:
    Federer 5.2.7, p. 542, the finite radial bound for the local kernel
    integral. Absorb the logarithm in two powers and use the original
    polar formula for each. This also controls the rate at which the
    norm integral over a ball about zero tends to zero. *)
Theorem essential_kernel_bounded_restriction_norm_integral (A:set X)
    (P Q:X->V) (radius e a b:R) :
  (0<m)%N -> 0<e -> 0<m%:R+(degree-e) -> 0<radius ->
  measure_measurable mu A -> (forall x, A x -> N x<=radius) ->
  norm_class_zero N NV punctured K ->
  kernel_logarithmic_polynomial degree P -> kernel_positively_homogeneous degree Q ->
  (forall x, punctured x -> K x=RealExponential.logarithm (N x)*:P x+Q x) ->
  0<=a -> 0<=b ->
  (forall x, N x = 1 -> NV (P x)<=a) -> (forall x, N x = 1 -> NV (Q x)<=b) ->
  let J p := (m%:R*euclidean_unit_ball_volume R m)*((m%:R+p)^-1*real_power radius (m%:R+p)) in
  exists c:R, is_measure_integral mu (real_total_integrand
    (fun x=>if pselect (A x) then NV (K x) else 0)) c%:E /\
    c <= (a/e)*(J (degree-e)+J (degree+e))+b*J degree.
Proof.
move=>hDim he hLow hRadius hA hAR hC hP hQ hK ha hb hPunit hQunit J.
have hMeas:=@essential_kernel_measurable R m V NV hNV K hC.
pose F x := if pselect (A x) then NV (K x) else 0.
have hF := @kernel_real_cutoff_measurable R X mu hm A (fun x=>NV (K x)) hA
  (@total_vector_norm_integrand_measurable R X V NV hNV mu hm K hMeas).
have hDegree : 0<m%:R+degree by lra.
have hHigh : 0<m%:R+(degree+e) by lra.
pose L := @essential_kernel_ball_power_integrand R m (degree-e) radius.
pose U := @essential_kernel_ball_power_integrand R m (degree+e) radius.
pose D := @essential_kernel_ball_power_integrand R m degree radius.
pose G x := (a/e)*(L x+U x)+b*D x.
have hL := @essential_kernel_ball_power_integral R m (degree-e) radius hDim hLow hRadius.
have hU := @essential_kernel_ball_power_integral R m (degree+e) radius hDim hHigh hRadius.
have hD := @essential_kernel_ball_power_integral R m degree radius hDim hDegree hRadius.
have hGsum := real_total_integral_add hm hL hU.
have hGL := @real_total_integral_scale R X mu hm _ _ (a/e) hGsum.
have hGR := @real_total_integral_scale R X mu hm _ _ b hD.
have hG := real_total_integral_add hm hGL hGR.
have hKn x (hx : punctured x) : A x -> NV (K x)<=G x.
  move=>hxA.
  have hNx : 0<N x by rewrite (@real_norm_positive R X N hN.1 hN.2).
  have hKx := @essential_kernel_norm_radial_bound R X V N NV hN hNV degree K P Q
    hP hQ hK a b x hPunit hQunit hx.
  have hLog := @kernel_logarithm_two_powers_bound R (N x) e hNx he.
  have hScale := ler_wpM2r ha hLog.
  have hAdd := lerD hScale (lexx b).
  apply: le_trans hKx _.
  apply: le_trans (ler_wpM2l (real_power_nonnegative (N x) degree) hAdd) _.
  rewrite /G /L /U /D /essential_kernel_ball_power_integrand hNx (hAR x hxA) /=.
  have hMinus := @real_power_add_exponents_positive R (N x) degree (-e) hNx.
  have hPlus := @real_power_add_exponents_positive R (N x) degree e hNx.
  change (is_true (real_power (N x) degree * ((real_power (N x) (-e)+real_power (N x) e)/e*a+b) <=
    a/e*(real_power (N x) (degree + - e)+real_power (N x) (degree+e))+b*real_power (N x) degree)).
  rewrite hMinus hPlus.
  have -> : real_power (N x) degree * ((real_power (N x) (-e)+real_power (N x) e)/e*a+b) =
    a/e*(real_power (N x) degree*real_power (N x) (-e)+
      real_power (N x) degree*real_power (N x) e)+b*real_power (N x) degree by ring.
  exact: lexx.
have hG0 x : 0<=G x.
  have hPos p : 0<=@essential_kernel_ball_power_integrand R m p radius x.
    rewrite /essential_kernel_ball_power_integrand; case: ifP=>_; [exact: real_power_nonnegative | exact: lexx].
  rewrite /G; apply: addr_ge0; last exact: mulr_ge0 hb (hPos _).
  exact: mulr_ge0 (divr_ge0 ha (ltW he)) (addr_ge0 (hPos _) (hPos _)).
have hAENe : measure_almost_everywhere mu [set x|x!=0].
  have hSingleton j : (0<j)%N -> @euclidean_lebesgue_measure R j [set 0] = 0%E.
    by case:j=> [|k] // _; exact: positive_euclidean_singleton_null.
  have hZero := hSingleton m hDim.
  have hEq : [set x : X |x!=0] = ~` [set 0].
    apply: funext=>x; apply: propext.
    change (is_true (x!=0) <-> x<>0).
    split; [by move/eqP | by move=>hx; apply/eqP].
  by rewrite hEq /measure_almost_everywhere setCK hZero.
have hDom : measure_almost_everywhere mu (partial_extended_le_locus
    (partial_extended_function_absolute_value (real_total_integrand F)) (real_total_integrand G)).
  apply: (measure_almost_everywhere_mono hm _ hAENe)=>x hx.
  exists (`|F x|)%:E, (G x)%:E; split.
  - exists (F x)%:E; split; first by apply/real_total_integrand_graph.
    by rewrite abse_EFin.
  - split; first by apply/real_total_integrand_graph.
    rewrite lee_fin /F; case:(pselect (A x))=>hxA.
    + rewrite (ger0_norm (real_seminorm_nonnegative hNV.1 _)); exact: hKn x hx hxA.
    + by rewrite normr0; exact: hG0.
have hGS : is_measure_summable mu (real_total_integrand G) by eexists; exact: hG.
have [[c hc] _] := measure_dominated_summable hm hF hGS hDom.
exists c; split; first exact hc.
have hOrder : measure_almost_everywhere mu (partial_extended_le_locus
    (real_total_integrand F) (real_total_integrand G)).
  apply: (measure_almost_everywhere_mono hm _ hAENe)=>x hx.
  exists (F x)%:E, (G x)%:E; split; first by apply/real_total_integrand_graph.
  split; first by apply/real_total_integrand_graph.
  rewrite lee_fin /F; case:(pselect (A x))=>hxA.
  - exact: hKn x hx hxA.
  - exact: hG0.
have hh := @measure_integral_monotone R X mu hm _ _ _ _ hc hG hOrder.
by rewrite lee_fin in hh.
Qed.

(** Source for [essential_kernel_compact_norm_integral]: Federer 5.2.7,
    p. 542, local summability of the kernel norm. Every compact set lies
    in a finite ball, and a logarithmic power can be bounded by radial
    powers with exponents still strictly above -m. *)
Theorem essential_kernel_compact_norm_integral :
  (0<m)%N -> 0<m%:R+degree ->
  norm_class_zero N NV punctured K ->
  @is_essentially_homogeneous_kernel R X V N degree K ->
  @is_locally_integrable_vector_field R X V N NV hN hNV mu K.
Proof.
move=>hDim hDegree hC [P [Q [hP [hQ hK]]]].
constructor; first exact: (@essential_kernel_measurable R m V NV hNV K hC).
move=>C.
pose A := smooth_compact_carrier C.
have hCompact : @compact M A := smooth_compact_is_compact C.
have hA := @euclidean_smooth_compact_lebesgue_measurable R m (fun _=>True) C.
have hIdentity : norm_class_zero N N setT (fun x:X=>x).
  apply: (@norm_continuous_whole_class_zero R X X N N hN hN (fun x=>x)).
  by move=>x; exact:cvg_id.
have [radius [hRadius hRadiusBound]] := @norm_class_zero_compact_bounded R X X N N hN hN
  setT A (fun x=>x) hCompact (fun _ _=>Logic.I) hIdentity.
have [a [b [ha [hb [hPunit hQunit]]]]] :=
  @essentially_homogeneous_kernel_bounded_unit_profiles R m V NV hNV degree K P Q hC hP hK.
pose e := (m%:R+degree)/2.
have he : 0<e by rewrite /e; lra.
have hLow : 0<m%:R+(degree-e) by rewrite /e; lra.
have [c [hc hBound]] := @essential_kernel_bounded_restriction_norm_integral A P Q radius e a b
  hDim he hLow hRadius hA hRadiusBound hC hP hQ hK ha hb hPunit hQunit.
by exists c.
Qed.
End EssentialLocalIntegral.
