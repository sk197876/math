(** Federer (1969), 5.2.8(5), p. 543, first conclusion, for every
    continuous linear functional of the kernel. If K is of class
    infinity on R^m - {0} and positively homogeneous of degree 1-m,
    then int_{S^(m-1)} <D_i K, a> dH^(m-1) = 0 for every continuous
    linear functional a. Federer's proof, p. 544, takes chi = 0 and
    lambda = 1-m in (1); here the scalar annular identity is applied
    to a o K on the annulus B(0,2) - B(0,1). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric RealMetricBackground
  NormDifferentialUP NormClassOneUP NormRegularity NormRegularityOperations
  NormRegularityLinearMaps NormDifferentialFiniteCalculus NormClassZeroWhole
  NormMetricContinuity CompactScalarVectorIdentification NormPartialDerivative
  EuclideanCoordinateMetric EuclideanLebesgueDimensions MetricClosedBalls
  HausdorffMeasure MeasureUP MeasureIntegralUP MeasureSubsetIntegral
  MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  PartialFunctionUP PartialFunctionBasic PartialFunctionPostcomposition
  MeasurableFunctionUP MeasurableGraphEquivalence MeasurableTotalCutoff
  MeasurableFunctionalEvaluation SummableRealFunctionUP RealSubsetIntegralAgreement
  RealSubsetIntegralGraph VectorDaniellPairingMeasurability
  ContinuousRealFunctional ContinuousRealFunctionalBound EuclideanSphereMeasurable
  RealPower RealPowerSuccessor RealPowerNaturalHausdorff
  RealExponentialSealed RealExponentialLaws
  EssentialHomogeneityUP EssentialKernelHigherDilation EssentialKernelMeasurability
  EssentialKernelUnitBounds EssentialKernelSphereProfileIntegral
  ScalarAnnularBoundary KernelSphereDilation KernelSphereVectorIntegral
  HomogeneousAnnulusPolarSegment HomogeneousAnnulusPolar
  KernelDerivativeMeanZeroHomogeneity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section KernelDerivativeMeanZeroFunctional.
Variable R : realType.
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Local Notation NS := (fun t : R^o => `|t|).
Local Notation hNS := (@scalar_absolute_value_norm R).

Section Existence.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) (m-1)).
Local Notation hH := (@hausdorff_measure_is_measure R (inner_metric_space ip) (m-1)).
Local Notation S := ([set u : X | N u = 1]).
Local Notation punctured := (fun w : X => is_true (w != 0)).

(** Source for [kernel_functional_sphere_integral_exists]: Federer
    5.2.8, p. 542, the finiteness of the integrals over S^(m-1) of
    continuous fields, as in the definition of kappa_p. If g is
    continuous off the origin and a is a continuous linear functional,
    then |a(g)| <= C ||g|| and the H^(m-1) integral of a o g over the
    unit sphere exists. *)
Lemma kernel_functional_sphere_integral_exists (g : X -> V) (a : {linear V -> R^o}) :
  (0 < m)%N -> norm_class_zero N NV punctured g -> is_continuous_real_functional hNV a ->
  exists kappa : R,
    is_measure_subset_integral H S (real_total_integrand (fun u => a (g u))) kappa%:E.
Proof.
move=> hDim hg ha.
have [C [hC hBound]] := continuous_real_functional_bound ha.
have hSP : S `<=` punctured.
  move=> u hu; rewrite -(@real_norm_positive R X N hN.1 hN.2).
  by rewrite (_ : N u = 1) ?ltr01.
have [q hq] := kernel_sphere_profile_integral hNV hDim hSP hg.
have hScaled := @kernel_sphere_subset_scale R _ H hH S (fun u => NV (g u)) q C hq.
have hG := proj1 (kernel_sphere_subset_cut_iff H S _ _) hScaled.
have hMeasG := @kernel_sphere_punctured_measurable R m (m-1) V NV hNV g hg.
have hS1 := @euclidean_norm_sphere_hausdorff_measurable R m (m-1) 1.
have hCut := @measurable_total_cutoff R _ (real_norm_metric_space hNV) H hH S
  (fun u : X => (g u : real_norm_metric_space hNV)) 0 hS1 hMeasG.
have hEv := @measurable_functional_evaluation R X V NV hNV H hH _ a hCut ha.
pose F (u : X) := a (if pselect (S u) then g u else 0).
have hMeasF : is_measure_measurable_function H (real_total_integrand F).
  apply: (measurable_function_graph_equivalent _ hEv)=> x y.
  rewrite real_total_integrand_graph; split.
  - by move=> [v [hv <-]]; rewrite -hv.
  - by move=> <-; exists (if pselect (S x) then g x else 0).
have hDom x : `|F x| <= (if pselect (S x) then C * NV (g x) else 0).
  rewrite /F; case: (pselect (S x))=> hx; first exact: hBound.
  by rewrite linear0 normr0.
have [kappa [hKappa _]] := real_total_dominated_integral hH hMeasF hG hDom.
exists kappa.
have hOn x : S x -> F x = a (g x).
  by move=> hx; rewrite /F; case: (pselect (S x)).
have hOff x : ~ S x -> F x = 0.
  move=> hx; rewrite /F; case: (pselect (S x))=> [hS|hS]; first by [].
  exact: linear0.
exact: (proj2 (@real_subset_integral_total R _ H S (fun u => a (g u)) F _ hOn hOff) hKappa).
Qed.
End Existence.

Section Successor.
Variable k : nat.
Local Notation n := k.+1.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation T := (real_norm_metric_space hN).
Local Notation ball := (fun r => @metric_closed_ball R T 0 r).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) k).
Local Notation hH := (@hausdorff_measure_is_measure R (inner_metric_space ip) k).
Local Notation S := ([set u : X | N u = 1]).
Local Notation mu := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation punctured := (fun w : X => is_true (w != 0)).
Local Notation E i := (@coordinate_basis R n i).

(** Source for [kernel_derivative_functional_mean_zero_successor]:
    Federer 5.2.8(5), p. 543, first conclusion, with the proof on
    p. 544 (chi = 0, lambda = 1-m in (1)), for a continuous linear
    functional a and m = k+1. The sphere terms of the annular identity
    for a o K on B(0,2) - B(0,1) are both equal to the unit-sphere
    integral of u_i <K(u), a>, since 2^(m-1+lambda) = 1. Hence the
    annulus integral of <D_i K, a> vanishes. By the polar computation
    for the degree -m it equals log 2 times the unit-sphere integral
    of <D_i K, a>. *)
Theorem kernel_derivative_functional_mean_zero_successor (i : 'I_n) (K Ki : X -> V)
    (a : {linear V -> R^o}) :
  norm_class_all_orders hN hNV punctured K ->
  (forall w, w != 0 -> has_norm_partial_derivative NV K w i (Ki w)) ->
  kernel_positively_homogeneous (1 - n%:R) K ->
  is_continuous_real_functional hNV a ->
  is_measure_subset_integral H S (real_total_integrand (fun u => a (Ki u))) 0%:E.
Proof.
move=> hK hKi hHom ha.
have h2 : (1 + 1 : R) != 0 by rewrite lt0r_neq0 // addr_gt0 // ltr01.
have [C [hC hBound]] := continuous_real_functional_bound ha.
pose alpha : Hom V R^o := hom_of_linear a.
have hAlpha : norm_bounded_linear NV NS alpha.
  by exists C; split; [exact: ltW hC | move=> v; rewrite hom_of_linearE; exact: hBound].
pose phi (w : X) : R^o := alpha (K w).
have hClass : norm_class_all_orders hN hNS punctured phi.
  move=> j; exact: (norm_class_postcompose_linear hNS hAlpha (hK j)).
have [DK hDK] := (norm_class_firstP hN hNV punctured K).1 (hK 1%N).
pose D (w : X) : Hom X R^o := hom_comp alpha (DK w).
have hD w : w != 0 -> has_norm_differential N NS punctured phi w (D w).
  move=> hw.
  exact: (norm_differential_postcompose hN (norm_class_one_differential hDK hw) hAlpha).
have hDKi w : w != 0 -> DK w (E i) = Ki w.
  move=> hw; exact: (norm_partial_derivative_unique hNV
    (norm_differential_partial hN hNV (norm_class_one_differential hDK hw) i) (hKi w hw)).
have hDi w : w != 0 -> D w (E i) = a (Ki w).
  by move=> hw; rewrite /D hom_compE hom_of_linearE (hDKi w hw).
have h12 : (1 : R) < 2 by rewrite ltr1n.
have [a0 [b0 [hShell [hInner hOuter]]]] :=
  scalar_punctured_annular_derivative_integral h2 i ltr01 h12 hClass hD.
pose F (w : X) := (N w)^-1 * w i * phi w.
have h20 : (0 : R) < 2 by rewrite ltr0n.
pose p : R := real_power 2 (1 - n%:R).
pose q := (2 : R) ^+ k.
have hq : q != 0 by rewrite /q expf_neq0 // lt0r_neq0.
have hpq : q * p = 1.
  have h := @real_power_add_exponents_positive R 2 k%:R (1 - n%:R) h20.
  rewrite (real_power_natural_exponent k (ltW h20)) in h.
  rewrite /q /p -h (_ : k%:R + (1 - n%:R) = 0); first exact: real_power_zero_exponent.
  by rewrite -natr1; ring.
have hUnit := @kernel_sphere_contraction_integral R n k F 2 b0 h20 hOuter.
have hOn u : S u -> F (2 *: u) = p * F u.
  move=> hu.
  have hu0 : u != 0.
    by rewrite -(@real_norm_positive R X N hN.1 hN.2) (_ : N u = 1) ?ltr01.
  have hu1 : N u = 1 := hu.
  rewrite /F /phi inner_normZ (gtr0_norm h20) hu1 mulr1 ffunE (hHom u 2 hu0 h20).
  rewrite linearZ /= -/p invr1 mul1r.
  have h2N : (2 : R) != 0 := lt0r_neq0 h20.
  change ((2 : R)^-1 * (2 * u i) * (p * alpha (K u)) = p * (u i * alpha (K u))).
  by rewrite (mulKf h2N) mulrCA.
have hpF := @real_subset_integral_agreement R _ H S
  (fun u => F (2 *: u)) (fun u => p * F u) _ hOn hUnit.
have hqF := @kernel_sphere_subset_scale R _ H hH S (fun u => p * F u) _ q hpF.
rewrite (mulVKf hq) in hqF.
have hF : is_measure_subset_integral H S (real_total_integrand F) b0%:E.
  apply: (@real_subset_integral_agreement R _ H S (fun u => q * (p * F u)) F _ _ hqF).
  by move=> u _; rewrite mulrA hpq mul1r.
have [hab] := measure_integral_unique hInner hF.
rewrite hab subrr in hShell.
have hBall r w : ball r w <-> N w <= r.
  change (N (0 - w) <= r <-> N w <= r).
  by rewrite sub0r (real_seminorm_negate hN.1).
have hShell0 : is_measure_subset_integral mu (ball 2 `\` ball 1)
    (real_total_integrand (fun w => a (Ki w))) 0%:E.
  apply: (@real_subset_integral_agreement R _ mu _ (fun w => D w (E i)) _ _ _ hShell).
  move=> w [_ hw1].
  have hw0 : w != 0.
    apply/eqP=> h0; apply: hw1; apply/(hBall 1 w).
    by rewrite h0 (real_seminorm_zero hN.1) ler01.
  exact: hDi.
have hKiC : norm_class_zero N NV punctured Ki :=
  kernel_partial_derivative_smooth_class_zero hK hKi.
have hHomKi : kernel_positively_homogeneous (- n%:R) Ki.
  move=> x t hx ht.
  rewrite (kernel_partial_derivative_homogeneous hNV hHom hKi hx ht).
  by congr (real_power _ _ *: _); ring.
pose f := fun w : X => (a (Ki w) : R^o).
have hMeasK := @essential_kernel_measurable R n V NV hNV Ki hKiC.
have hMeasF := @measurable_functional_evaluation R X V NV hNV mu hm _ a hMeasK ha.
have hMeas : is_measure_measurable_function mu (real_total_integrand f).
  apply: (measurable_function_graph_equivalent _ hMeasF)=> x y.
  rewrite real_total_integrand_graph; split.
  - by move=> [v [hv <-]]; rewrite -hv.
  - by move=> <-; exists (Ki x).
have hHomf : kernel_positively_homogeneous (- n%:R) f.
  by move=> x t hx ht; rewrite /f (hHomKi x t hx ht) linearZ.
have hAcont : norm_class_zero NV NS setT (fun v : V => (a v : R^o)).
  apply: (@norm_continuous_whole_class_zero R V R^o NV NS hNV hNS (fun v => a v))=> v.
  exact: continuous_comp (ha v)
    (@real_scalar_norm_identity_continuous R (a v : real_line_metric R)).
have hCl := norm_class_compose_on (fun _ _ => Logic.I)
  ((norm_class_zeroP hN hNV punctured Ki).2 hKiC) ((norm_class_zeroP hNV hNS setT _).2 hAcont).
have hf : norm_class_zero N NS punctured f := norm_class_continuous hCl.
have hP : kernel_logarithmic_polynomial (- n%:R) (fun _ : X => (0 : R^o)) by left.
have hLog x : punctured x -> f x = RealExponential.logarithm (N x) *: (0 : R^o) + f x.
  by move=> _; rewrite scaler0 add0r.
have [A0 [B [_ [_ [_ hB]]]]] :=
  @essentially_homogeneous_kernel_bounded_unit_profiles R n R^o NS hNS (- n%:R) f
    (fun _ => 0) f hf hP hLog.
have [kappa hKappa] := @kernel_functional_sphere_integral_exists n Ki a (ltn0Sn k) hKiC ha.
have hc := @logarithm_segment_integral R 1 2 ltr01 (ltW h12).
have hExp : n%:R + - n%:R - 1 = - 1 :> R by rewrite addrN sub0r.
rewrite -hExp in hc.
have hPolar := @scalar_homogeneous_annulus_integral R n f (- n%:R) B kappa 1 2 _
  (ltn0Sn k) ltr01 (ltW h12) hMeas hHomf hB hKappa hc.
have [hk0] := measure_integral_unique hPolar hShell0.
have hLog2 : RealExponential.logarithm (2 : R) - RealExponential.logarithm 1 != 0.
  rewrite real_logarithm_one subr0; apply/eqP=> hl.
  have hle : RealExponential.logarithm (2 : R) <= RealExponential.logarithm 1.
    by rewrite hl real_logarithm_one.
  rewrite real_logarithm_order // ?ltr01 // in hle.
  by move: hle; rewrite leNgt h12.
have hkappa : kappa = 0.
  by move/eqP: hk0; rewrite mulf_eq0 (negPf hLog2) orbF=> /eqP.
rewrite hkappa subSS subn0 in hKappa.
exact: hKappa.
Qed.
End Successor.

Section General.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) (m-1)).
Local Notation S := ([set u : X | N u = 1]).
Local Notation punctured := (fun w : X => is_true (w != 0)).

(** Source for [kernel_derivative_functional_mean_zero]: Federer
    5.2.8(5), p. 543, first conclusion, int_{S^(m-1)} D_i K dH^(m-1) = 0,
    evaluated by every continuous linear functional a, in every
    positive dimension m. Here K is of class infinity on R^m - {0},
    positively homogeneous of degree 1-m, with partial derivatives
    D_i K = Ki off the origin. *)
Theorem kernel_derivative_functional_mean_zero (i : 'I_m) (K Ki : X -> V)
    (a : {linear V -> R^o}) :
  (0 < m)%N ->
  norm_class_all_orders hN hNV punctured K ->
  (forall w, w != 0 -> has_norm_partial_derivative NV K w i (Ki w)) ->
  kernel_positively_homogeneous (1 - m%:R) K ->
  is_continuous_real_functional hNV a ->
  is_measure_subset_integral H S (real_total_integrand (fun u => a (Ki u))) 0%:E.
Proof.
case: m i K Ki=> [|k] i K Ki; first by [].
move=> _ hK hKi hHom ha.
rewrite subSS subn0.
exact: (@kernel_derivative_functional_mean_zero_successor k i K Ki a hK hKi hHom ha).
Qed.
End General.
End KernelDerivativeMeanZeroFunctional.
