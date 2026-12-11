(** Federer (1969), 5.2.8(1), pp. 543–544: auxiliary facts for the
    partial derivatives of the truncated convolutions g_eps. The
    vector integrals over the annulus and over the spheres of
    radius r exist for bounded continuous inputs, and they depend
    on the input in a Lipschitz manner with respect to the supremum
    norm. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm InnerMetric HilbertFormCompactness FiniteCoordinates
  FiniteNormEquivalence RealNormUP NormMetric CompleteMetricUP VectorDaniellHypotheses
  NormDifferentialUP NormClassOneUP NormRegularity NormClassOneDirectionalField
  NormedCurveDerivativeUP NormPartialDerivative NormBoundedBilinearUP RealPower
  RealPowerSuccessor EuclideanCoordinateMetric EuclideanLebesgueDimensions
  SmoothCompactSet PartialFunctionBasic MeasureUP MeasurableFunctionUP
  MeasurableTotalCutoff LocallyIntegrableVectorFieldUP MeasureIntegralUP
  MeasureSubsetIntegral SummableRealFunctionUP SummableRealArithmetic HausdorffMeasure
  EuclideanSphereMeasurable MeasureVectorIntegralUP TotalVectorIntegralDomination
  TotalVectorIntegralArithmetic TotalVectorIntegralEstimate EssentialHomogeneityUP
  EssentialKernelSphereProfileIntegral NormClassZeroScalarProduct NormClassZeroBilinear
  KernelSphereDilation KernelSphereVectorIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section TruncatedKernelPartialLemmas.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation punctured := (fun w : X => is_true (w != 0)).
Local Notation sphere := (fun r : R => [set w : X | N w = r]).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) (m-1)).
Local Notation hH := (@hausdorff_measure_is_measure R (inner_metric_space ip) (m-1)).
Variables U V W : lmodType R.
Variables (NU : U -> R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNU : is_real_norm NU) (hNV : is_real_norm NV)
  (hNW : is_real_norm NW).
Variable B : U -> V -> W.
Hypothesis hB : bilinear B.
Hypothesis hPair : forall u v, NW (B u v) <= NU u * NV v.
Local Notation WT := (real_norm_metric_space hNW).

(** Source for [truncated_sphere_kernel_norm_integral]: Federer
    5.2.7, p. 542, and 5.2.8(1), p. 544. The norm of a kernel
    continuous on the punctured space has a finite H^(m-1) integral
    over the sphere of every positive radius r, namely r^(m-1) times
    the unit-sphere integral of the dilated kernel. *)
Lemma truncated_sphere_kernel_norm_integral (K : X -> V) (r : R) :
  (0 < m)%N -> 0 < r -> norm_class_zero N NV punctured K ->
  exists kappa : R, is_measure_subset_integral H (sphere r)
    (real_total_integrand (fun w => NV (K w))) kappa%:E.
Proof.
move=> hm0 hr hK.
have [b hb] := essential_kernel_sphere_dilate_integral hNV hm0 hr hK.
exists (r ^+ (m-1) * b).
exact: (kernel_sphere_dilation_integral (F := fun w => NV (K w)) hr hb).
Qed.

(** Source for [truncated_sphere_vector_integral_exists]: Federer
    5.2.8(1), p. 544, the H^(m-1) integrals over the sphere of radius
    r in the proof. For a bounded continuous input the integral of
    |w|^(-1) w_i <chi(x-w)-y, K(w)> over that sphere exists: the
    integrand is measurable and dominated by a multiple of |K|. *)
Lemma truncated_sphere_vector_integral_exists (K : X -> V) (g : X -> U)
    (i : 'I_m) (x : X) (y : U) (r Mg : R) :
  (0 < m)%N -> 0 < r -> norm_class_zero N NV punctured K ->
  norm_class_zero N NU (fun _ => True) g -> (forall z, NU (g z) <= Mg) ->
  is_separable_normed_space hNW -> is_complete_metric_space WT ->
  exists S : W, is_measure_vector_integral H (partial_function_total (fun w =>
    ((if pselect (sphere r w) then ((N w)^-1 * w i) *: B (g (x-w) - y) (K w)
      else 0 : W) : WT))) S.
Proof.
move=> hm0 hr hK hg hMg hSep hComplete.
have [kappa hkappa] := truncated_sphere_kernel_norm_integral hm0 hr hK.
have hInt a : punctured a -> norm_domain_interior N punctured a.
  by move=> ha; exact: (hK a ha).1.
have hIn := kernel_sphere_input_class_zero x y 1 hInt hg.
have hCo := kernel_sphere_coordinate_class_zero i hInt.
have hScK := norm_class_zero_scalar_product hNV hCo hK.
have hBnd : norm_bounded_bilinear NU NV NW B.
  split; first exact hB.
  exists 1; split; first exact ler01.
  by move=> u v; rewrite mul1r.
have hG := norm_class_zero_bilinear hNU hNV hNW hBnd hIn hScK.
have hGEq : (fun u : X => B (g (x - 1 *: u) - y) ((u i : R^o) *: K u)) =
    (fun u : X => u i *: B (g (x - u) - y) (K u)).
  by apply: funext=> u; rewrite (bilZr hB) scale1r.
rewrite hGEq in hG.
have hMeas := kernel_sphere_punctured_measurable (m-1) hNW hG.
have hSr := @euclidean_norm_sphere_hausdorff_measurable R m (m-1) r.
have hCut := @measurable_total_cutoff R _ WT H hH (sphere r)
  (fun u : X => (u i *: B (g (x - u) - y) (K u) : WT)) 0 hSr hMeas.
pose c := r * (Mg + NU y).
have hDom : is_measure_integral H (real_total_integrand (fun u : X =>
    if pselect (sphere r u) then c * NV (K u) else 0)) (c * kappa)%:E.
  apply/kernel_sphere_subset_cut_iff.
  exact: (@kernel_sphere_subset_scale R _ H hH (sphere r) (fun u => NV (K u))
    kappa c hkappa).
have hBound (u : X) :
    NW (if pselect (sphere r u) then u i *: B (g (x - u) - y) (K u) else 0) <=
    (if pselect (sphere r u) then c * NV (K u) else 0).
  case: (pselect (sphere r u))=> hu /=.
  - rewrite (real_seminorm_scale hNW.1).
    have hu1 : N u = r := hu.
    have hui : `|u i| <= r by rewrite -hu1; exact: euclidean_coordinate_norm_bound.
    have hgy : NU (g (x - u) - y) <= Mg + NU y.
      apply: le_trans (real_seminorm_triangle hNU.1 _ _) _.
      by rewrite (real_seminorm_negate hNU.1) lerD2r.
    have hNV0 := real_seminorm_nonnegative hNV.1 (K u).
    have hNW0 := real_seminorm_nonnegative hNW.1 (B (g (x - u) - y) (K u)).
    apply: le_trans (ler_wpM2r hNW0 hui) _.
    rewrite /c -mulrA.
    exact: (ler_wpM2l (ltW hr) (le_trans (hPair _ _) (ler_wpM2r hNV0 hgy))).
  - by rewrite (real_seminorm_zero hNW.1).
have [z [hz _]] := @dominated_total_vector_integral_exists R _ W NW hNW hComplete
  H hH _ _ (c * kappa) hSep hCut hDom hBound.
have hzs := @total_vector_integral_scale R _ W NW hNW H hH _ _ r^-1 hz.
exists (r^-1 *: z).
have hfun : (fun w : X => (r^-1 *: (if pselect (sphere r w)
      then w i *: B (g (x - w) - y) (K w) else 0) : WT)) =
    (fun w : X => ((if pselect (sphere r w)
      then ((N w)^-1 * w i) *: B (g (x - w) - y) (K w) else 0 : W) : WT)).
  apply: funext=> w; case: (pselect (sphere r w))=> hw /=; last by rewrite scaler0.
  have hw' : N w = r := hw.
  by rewrite hw' scalerA.
by rewrite hfun in hzs.
Qed.

(** Source for [truncated_sphere_difference]: Federer 5.2.8(1),
    p. 544, supporting the regularisation in the first line of the
    proof. If two inputs differ by at most eps everywhere, then their
    sphere integrals differ by at most eps times the H^(m-1) integral
    of |K| over the sphere, because ||w|^(-1) w_i| <= 1. *)
Lemma truncated_sphere_difference (K : X -> V) (g1 g2 : X -> U) (i : 'I_m)
    (x : X) (y : U) (r kappa eps : R) (S1 S2 : W) :
  is_measure_subset_integral H (sphere r)
    (real_total_integrand (fun w => NV (K w))) kappa%:E ->
  (forall z, NU (g1 z - g2 z) <= eps) ->
  is_measure_vector_integral H (partial_function_total (fun w =>
    ((if pselect (sphere r w) then ((N w)^-1 * w i) *: B (g1 (x-w) - y) (K w)
      else 0 : W) : WT))) S1 ->
  is_measure_vector_integral H (partial_function_total (fun w =>
    ((if pselect (sphere r w) then ((N w)^-1 * w i) *: B (g2 (x-w) - y) (K w)
      else 0 : W) : WT))) S2 ->
  NW (S1 - S2) <= eps * kappa.
Proof.
move=> hkappa heps h1 h2.
have hD := @total_vector_integral_subtract R _ W NW hNW H hH _ _ _ _ h1 h2.
have hDom : is_measure_integral H (real_total_integrand (fun u : X =>
    if pselect (sphere r u) then eps * NV (K u) else 0)) (eps * kappa)%:E.
  apply/kernel_sphere_subset_cut_iff.
  exact: (@kernel_sphere_subset_scale R _ H hH (sphere r) (fun u => NV (K u))
    kappa eps hkappa).
apply: (@total_vector_integral_dominated_norm R _ W NW hNW H hH _ _ _ _ hD hDom).
move=> w; case: (pselect (sphere r w))=> hw /=; last first.
  by rewrite subrr (real_seminorm_zero hNW.1).
rewrite -scalerBr -(bilBl hB) opprB addrA subrK (real_seminorm_scale hNW.1).
have hc : `|(N w)^-1 * w i| <= 1.
  case: (eqVneq (N w) 0)=> [->|hN0]; first by rewrite invr0 mul0r normr0 ler01.
  have hpos : 0 < N w by rewrite lt_neqAle eq_sym hN0 inner_norm_nonnegative.
  rewrite normrM normfV (ger0_norm (inner_norm_nonnegative ip w)) mulrC.
  rewrite ler_pdivrMr // mul1r.
  exact: euclidean_coordinate_norm_bound.
have hNV0 := real_seminorm_nonnegative hNV.1 (K w).
have hNW0 := real_seminorm_nonnegative hNW.1 (B (g1 (x - w) - g2 (x - w)) (K w)).
apply: le_trans (ler_wpM2r hNW0 hc) _.
rewrite mul1r; exact: le_trans (hPair _ _) (ler_wpM2r hNV0 (heps _)).
Qed.

(** Source for [truncated_ball_compact]: Federer 5.2.8, p. 542.
    The closed ball of radius r about the origin, as a compact set
    on which a locally summable kernel has a finite norm integral. *)
Local Definition truncated_ball_compact (r : R) :=
  @Build_smooth_compact_set R X N hN setT [set w | N (w-0) <= r]
    (fun _ _ => Logic.I)
    (@finite_norm_closed_ball_compact R X m (@coordinate_basis R m)
      (@coordinate_basisP R m) N hN 0 r).

(** Source for [truncated_ball_norm_integral]: Federer 5.2.8,
    p. 542, and 4.1.2, p. 347. A locally summable kernel has a finite
    norm integral over the closed ball of radius r. *)
Lemma truncated_ball_norm_integral (L : X -> V) (r : R) :
  @is_locally_integrable_vector_field R X V N NV hN hNV mu L ->
  exists alpha : R, is_measure_integral mu (real_total_integrand (fun w =>
    if pselect (N (w-0) <= r) then NV (L w) else 0)) alpha%:E.
Proof.
move=> hL; exact: (locally_integrable_vector_compact_norm hL (truncated_ball_compact r)).
Qed.

(** Source for [truncated_annulus_difference]: Federer 5.2.8(1),
    p. 544, supporting the regularisation in the first line of the
    proof. For a kernel L vanishing outside B(0,r), the integrals of
    <chi_1(x-w), L(w)> and <chi_2(x-w), L(w)> differ by at most eps
    times the integral of |L| over B(0,r) whenever |chi_1-chi_2| <= eps. *)
Lemma truncated_annulus_difference (L : X -> V) (g1 g2 : X -> U) (x : X)
    (r alpha eps : R) (A1 A2 : W) :
  (forall w, r < N w -> L w = 0) ->
  is_measure_integral mu (real_total_integrand (fun w =>
    if pselect (N (w-0) <= r) then NV (L w) else 0)) alpha%:E ->
  (forall z, NU (g1 z - g2 z) <= eps) ->
  is_measure_vector_integral mu
    (partial_function_total (fun w => (B (g1 (x-w)) (L w) : WT))) A1 ->
  is_measure_vector_integral mu
    (partial_function_total (fun w => (B (g2 (x-w)) (L w) : WT))) A2 ->
  NW (A1 - A2) <= eps * alpha.
Proof.
move=> hOff halpha heps h1 h2.
have hD := @total_vector_integral_subtract R X W NW hNW mu hm _ _ _ _ h1 h2.
have hScalar := @real_total_integral_scale R X mu hm _ alpha eps halpha.
apply: (@total_vector_integral_dominated_norm R X W NW hNW mu hm _ _ _ _ hD hScalar).
move=> w; rewrite -(bilBl hB).
case: (pselect (N (w-0) <= r))=> hw.
- exact: le_trans (hPair _ _)
    (ler_wpM2r (real_seminorm_nonnegative hNV.1 _) (heps _)).
- have hFar : r < N w by rewrite ltNge; apply/negP=> h; apply: hw; rewrite subr0.
  by rewrite (hOff _ hFar) (bil0r hB) (real_seminorm_zero hNW.1) mulr0.
Qed.
End TruncatedKernelPartialLemmas.
