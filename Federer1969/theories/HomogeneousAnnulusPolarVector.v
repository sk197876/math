(** Federer (1969), 5.2.8(3), p. 544: if K is positively homogeneous
    of degree -m and int_{S^(m-1)} K dH^(m-1) = 0, then
    int_{B(0,rho)-B(0,eps)} K dL^m = int_eps^rho r^(-1) 0 dr = 0.
    The identity is proved for every continuous linear functional of
    the kernel and then for the vector integral of the cut kernel. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormMetric RealMetricBackground
  NormClassOneUP NormClassZeroWhole NormRegularity NormRegularityOperations
  ScalarApproximateTargetTopology CompleteMetricUP
  EuclideanLebesgueDimensions EuclideanNormClosedBalls MetricClosedBalls TopologicalBorel
  EuclideanDistributionMeasureContext MeasureFiniteClosure MeasureUP
  LebesgueScalarMeasure HausdorffMeasure RealPower RealExponentialSealed
  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralGraphEquivalence
  PartialFunctionUP PartialFunctionBasic PartialFunctionPostcomposition PartialZeroExtension
  MeasurableFunctionUP MeasurableGraphEquivalence MeasurableTotalCutoff
  SummableRealFunctionUP ExtendedRealOrderTopology
  ContinuousRealFunctional MeasureVectorIntegralUP MeasurableFunctionalEvaluation
  TotalVectorNormIntegrability VectorDaniellHypotheses
  EssentialHomogeneityUP EssentialKernelMeasurability EssentialKernelUnitBounds
  HomogeneousAnnulusPolarSegment HomogeneousAnnulusPolarIntegrable HomogeneousAnnulusPolar.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AnnulusPolarVector.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation T := (real_norm_metric_space hN).
Local Notation ball := (fun r => @metric_closed_ball R T 0 r).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) (m-1)).
Local Notation S := ([set x : X | N x = 1]).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation absN := (fun t : R^o => `|t|).
Local Notation habs := (@scalar_absolute_value_norm R).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Local Notation Y := (real_norm_metric_space hNV).
Variable K : X -> V.
Local Notation cut A := (fun w => if pselect (A w) then K w else 0).

(** Source for [homogeneous_annulus_functional_integral_zero]:
    Federer 5.2.8(3), p. 544, proof:
    int_{B(0,rho)-B(0,eps)} K dL^m = int_eps^rho r^(-1) 0 dr = 0,
    for every continuous linear functional a applied to K. The scalar
    kernel a o K is continuous off the origin and positively
    homogeneous of degree -m, so the polar computation applies with
    r^(m-m-1) = r^(-1). *)
Theorem homogeneous_annulus_functional_integral_zero (a : {linear V -> R^o}) e rho :
  (0 < m)%N -> 0 < e -> e <= rho -> is_continuous_real_functional hNV a ->
  norm_class_zero N NV punctured K -> kernel_positively_homogeneous (- m%:R) K ->
  is_measure_subset_integral H S (real_total_integrand (fun x => a (K x))) 0%:E ->
  is_measure_subset_integral mu (ball rho `\` ball e)
    (real_total_integrand (fun w => a (K w))) 0%:E.
Proof.
move=> hDim he her ha hK hHom hSphere.
pose f := fun w : X => (a (K w) : R^o).
have hMeasK := @essential_kernel_measurable R m V NV hNV K hK.
have hMeasF := @measurable_functional_evaluation R X V NV hNV mu hm _ a hMeasK ha.
have hMeas : is_measure_measurable_function mu (real_total_integrand f).
  apply: (measurable_function_graph_equivalent _ hMeasF)=> x y.
  rewrite real_total_integrand_graph; split.
  - by move=> [v [hv <-]]; rewrite -hv.
  - by move=> <-; exists (K x).
have hHomf : kernel_positively_homogeneous (- m%:R) f.
  by move=> x t hx ht; rewrite /f (hHom x t hx ht) linearZ.
have hAcont : norm_class_zero NV absN setT (fun v : V => (a v : R^o)).
  apply: (@norm_continuous_whole_class_zero R V R^o NV absN hNV habs (fun v => a v))=> v.
  exact: continuous_comp (ha v) (@real_scalar_norm_identity_continuous R (a v : real_line_metric R)).
have hClass := norm_class_compose_on (fun _ _ => Logic.I) ((norm_class_zeroP hN hNV punctured K).2 hK)
  ((norm_class_zeroP hNV habs setT _).2 hAcont).
have hf : norm_class_zero N absN punctured f := norm_class_continuous hClass.
have hP : kernel_logarithmic_polynomial (- m%:R) (fun _ : X => (0 : R^o)) by left.
have hLog x : punctured x -> f x = RealExponential.logarithm (N x) *: (0 : R^o) + f x.
  by move=> _; rewrite scaler0 add0r.
have [A0 [B [_ [_ [_ hB]]]]] :=
  @essentially_homogeneous_kernel_bounded_unit_profiles R m R^o absN habs (- m%:R) f
    (fun _ => 0) f hf hP hLog.
have hc := @logarithm_segment_integral R e rho he her.
have hExp : m%:R + - m%:R - 1 = - 1 :> R by rewrite addrN sub0r.
rewrite -hExp in hc.
have h := @scalar_homogeneous_annulus_integral R m f (- m%:R) B 0 e rho _
  hDim he her hMeas hHomf hB hSphere hc.
by rewrite mul0r in h.
Qed.

(** Source for [sphere_vector_integral_functionals]: Federer 2.4.12,
    p. 87, supporting 5.2.8(3), p. 544. If int_{S^(m-1)} K dH^(m-1) = 0
    as a vector integral, then int_{S^(m-1)} a o K dH^(m-1) = 0 for
    every continuous linear functional a. *)
Lemma sphere_vector_integral_functionals :
  is_measure_vector_integral H
    (partial_function_zero_extension (0 : Y) S (partial_function_total (fun x => (K x : Y)))) 0 ->
  forall a : {linear V -> R^o}, is_continuous_real_functional hNV a ->
    is_measure_subset_integral H S (real_total_integrand (fun x => a (K x))) 0%:E.
Proof.
move=> [_ hInt] a ha.
have h := hInt a ha; rewrite linear0 in h.
apply: (measure_integral_graph_equivalent _ h)=> u y.
rewrite partial_function_zero_extension_graph real_total_integrand_graph; split.
- move=> [v [hv <-]].
  move: hv; rewrite partial_function_zero_extension_graph=> [[[hu hv]|[hu hv]]].
  + by left; split=> //; rewrite -hv.
  + by right; split=> //; rewrite hv linear0.
- move=> [[hu hy]|[hu hy]].
  + exists (K u); split; last by rewrite -hy.
    by rewrite partial_function_zero_extension_graph; left.
  + exists 0; split; last by rewrite hy linear0.
    by rewrite partial_function_zero_extension_graph; right.
Qed.

(** Source for [homogeneous_annulus_vector_integral_zero]: Federer
    5.2.8(3), p. 544, proof:
    int_{B(0,rho)-B(0,eps)} K dL^m = 0,
    as a vector integral in the sense of 2.4.12. The cut kernel is
    summable because its norm is bounded on the annulus; separability
    of the range space gives its strong measurability. *)
Theorem homogeneous_annulus_vector_integral_zero e rho :
  (0 < m)%N -> 0 < e -> e <= rho -> is_separable_normed_space hNV ->
  norm_class_zero N NV punctured K -> kernel_positively_homogeneous (- m%:R) K ->
  (forall a : {linear V -> R^o}, is_continuous_real_functional hNV a ->
    is_measure_subset_integral H S (real_total_integrand (fun x => a (K x))) 0%:E) ->
  is_measure_vector_integral mu
    (partial_function_total (fun w => (cut (ball rho `\` ball e) w : Y))) 0.
Proof.
move=> hDim he her hSep hK hHom hSphere.
pose A := ball rho `\` ball e.
have hBall r : measure_measurable mu (ball r).
  exact: (@euclidean_distribution_measure_borel R m (ball r)
    (closed_borel_set (@metric_closed_ball_closed R T 0 r))).
have hA : measure_measurable mu A :=
  @measure_measurable_difference R X mu hm _ _ (hBall rho) (hBall e).
have hMeasK := @essential_kernel_measurable R m V NV hNV K hK.
have hMeasCut := @measurable_total_cutoff R X Y mu hm A (fun w => (K w : Y)) 0 hA hMeasK.
have hMeasNorm := @total_vector_norm_integrand_measurable R X V NV hNV mu hm K hMeasK.
have hHomN : kernel_positively_homogeneous (- m%:R) (fun w => (NV (K w) : R^o)).
  move=> x t hx ht; rewrite (hHom x t hx ht) (real_seminorm_scale hNV.1).
  by rewrite (ger0_norm (real_power_nonnegative _ _)).
have hP : kernel_logarithmic_polynomial (- m%:R) (fun _ : X => (0 : V)) by left.
have hLog x : punctured x -> K x = RealExponential.logarithm (N x) *: (0 : V) + K x.
  by move=> _; rewrite scaler0 add0r.
have [A0 [B [_ [_ [_ hB]]]]] :=
  @essentially_homogeneous_kernel_bounded_unit_profiles R m V NV hNV (- m%:R) K
    (fun _ => 0) K hK hP hLog.
have hBN u : N u = 1 -> `|(NV (K u) : R^o)| <= B.
  by move=> hu; rewrite ger0_norm ?(real_seminorm_nonnegative hNV.1) // hB.
have hAnn x : A x -> e < N x /\ N x <= rho.
  move=> [h1 h2]; split.
  - rewrite ltNge; apply/negP=> h; apply: h2.
    change (@metric_closed_ball R T 0 e x).
    rewrite (@euclidean_norm_closed_ballE R m 0 e).
    by change (N (x-0) <= e); rewrite subr0.
  - move: h1; change (@metric_closed_ball R T 0 rho x -> N x <= rho).
    rewrite (@euclidean_norm_closed_ballE R m 0 rho).
    by change (N (x-0) <= rho -> N x <= rho); rewrite subr0.
have [b hb] := @homogeneous_annulus_integrable R m (fun w => (NV (K w) : R^o)) A (- m%:R) B e rho
  hDim he her hA hAnn hMeasNorm hHomN hBN.
have hbCut : is_measure_integral mu (real_total_integrand (fun w => NV (cut A w))) b%:E.
  apply: (measure_integral_graph_equivalent _ hb)=> x y.
  rewrite !real_total_integrand_graph.
  case: (pselect (A x))=> hx //.
  by rewrite (real_seminorm_zero hNV.1).
split.
  exact: (@total_vector_lone_from_norm_integral R X V NV hNV mu hm (cut A) b hSep hMeasCut hbCut).
move=> a ha; rewrite linear0.
have hZero := homogeneous_annulus_functional_integral_zero hDim he her ha hK hHom (hSphere a ha).
have hCut := (pselect_cutoff_subset_integral _ _ _ _).2 hZero.
apply: (measure_integral_graph_equivalent _ hCut)=> x y.
rewrite real_total_integrand_graph; split.
- move=> <-; exists (cut A x); split=> //.
  by case: (pselect (A x))=> hx //; rewrite linear0.
- move=> [v [hv <-]]; rewrite -hv.
  by case: (pselect (A x))=> hx //; rewrite linear0.
Qed.
End AnnulusPolarVector.
