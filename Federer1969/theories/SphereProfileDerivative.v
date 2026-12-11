(** Federer (1969), 5.2.11, p. 548: differentiation under the integral
    sign in
      F(y) = int_{S^(m-1)} phi(y . u) W(u) dH^(m-1) u,
    the form of H_v(y) and of its partial derivatives, where W is
    continuous on R^m ~ {0} with values in a separable Banach space.
    If phi is continuous on R ~ {0}, has derivative phi'(s) at each
    s <> 0, phi' is continuous on R ~ {0} and bounded by C (1 +
    |log|s||) on bounded sets, and the difference quotients of phi
    satisfy the estimate of EllipticKernelLogEstimate.v, then for
    x <> 0
      D_i F(x) = int_{S^(m-1)} phi'(x . u) u_i W(u) dH^(m-1) u.
    The majorant u |-> C (1 + |log|x . u||) is H^(m-1) summable over
    S^(m-1) (5.2.10, p. 546), the exceptional set {u : x . u = 0} is
    H^(m-1) null, and the conclusion follows from Lebesgue's dominated
    convergence theorem 2.4.9, p. 85 (DominatedParametricPartial.v).
    This covers G'' = log|s| for m even, where the integrand of the
    second derivatives is not continuous. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology normedtype lra ring.
From Federer Require Import Hom Bilinear RealMetricBackground RealNormUP
  NormMetric GrassmannAbbreviations FiniteCoordinates InnerProductUP
  EuclideanInnerProduct CoordinateProjection InnerNorm InnerMetric
  HilbertFormCompactness EuclideanCoordinateMetric NormClassOneUP
  NormDifferentialUP NormRegularity NormRegularityOperations
  InnerNormInequalities NormClassZeroTopology
  NormClassZeroComposition NormClassZeroScalarProduct
  NormClassHigherRestriction NormClassHigherDerivative
  NormCompactFunctionBound NormDirectionalLimitation NormPartialDerivative
  NormedCurveDerivativeUP NormedCurveChainRule RealCurveDerivativeUP
  NormedAffineCurve CompleteMetricUP VectorDaniellHypotheses
  HausdorffMeasure MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP PartialFunctionUP PartialFunctionBasic
  MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic
  MeasureVectorIntegralUP TotalVectorIntegralDomination
  MeasurableScalarVectorProduct MeasurableTotalCutoff
  TotalScalarMeasurability EuclideanSphereMeasurable
  KernelSphereVectorIntegral SphereIntegralWeight SphereIntegralMomentForm
  SphereIntegralKernel RealExponentialUP RealExponentialSealed
  LaplacianProjectionSphere EllipticSymbolProfile EllipticKernelLogEstimate
  DominatedParametricPartial.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SphereProfileDerivative.
Variable R : realType.
Variable m : nat.
Hypothesis hm : (0 < m)%N.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation M := (inner_metric_space ip).
Local Notation H := (@hausdorff_measure R M (m - 1)).
Local Notation hH := (@hausdorff_measure_is_measure R M (m - 1)).
Local Notation S := ([set u : X | N u = 1]).
Local Notation punctured := (fun w : X => is_true (w != 0)).
Local Notation e := (@coordinate_basis R m).
Local Notation log := (@RealExponential.logarithm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation nonzero := (fun s : R^o => is_true (s != 0)).
Local Notation cut F := (fun u : X => if pselect (S u) then F u else 0).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Local Notation Vm := (real_norm_metric_space hNV).
Hypothesis hVs : is_separable_normed_space hNV.
Hypothesis hVc : is_complete_metric_space Vm.
Local Notation vtot f := (partial_function_total (fun u => (f u : Vm))).

(** Source for [sphere_log_weight_summable]: Federer 5.2.10, p. 546:
    for x <> 0, u |-> 1 + |log|x . u|| is H^(m-1) summable over
    S^(m-1). *)
Lemma sphere_log_weight_summable (x : X) : x != 0 ->
  summable_real_functions H (cut (fun u => log_weight (dot x u))).
Proof.
move=> hx.
have [c hc] := @sphere_log_coordinate R m (Ordinal hm).
have hd := sphere_log_dot hm hx hc.
have hd' : summable_real_functions H (cut (fun u => log `|dot x u|)).
  by eexists; exact: hd.
have hA := summable_real_absolute hH hd'.
have h1 : summable_real_functions H (cut (fun _ => 1)).
  by eexists; exact: (@sphere_constant_integral R m hm).
have hs := summable_real_add hH h1 hA.
move: hs; congr (summable_real_functions _ _); apply: funext=> u.
by case: pselect=> hu //=; rewrite normr0 addr0.
Qed.

(** Source for [sphere_bound_summable]: Federer 3.2.13, p. 251: a
    constant is H^(m-1) summable over S^(m-1). *)
Lemma sphere_constant_summable (c : R) :
  summable_real_functions H (cut (fun _ => c)).
Proof.
have h := real_total_integral_scale hH c (@sphere_constant_integral R m hm).
have h' : summable_real_functions H
    (fun u => c * (if pselect (S u) then 1 else 0)) by eexists; exact: h.
move: h'; congr (summable_real_functions _ _).
by apply: funext=> u; case: (pselect (S u))=> hu; rewrite ?mulr1 ?mulr0.
Qed.

(** Source for [sphere_field_bounded]: a field W continuous on
    R^m ~ {0} is bounded on the compact set S^(m-1), Federer 2.5.10,
    p. 101. *)
Lemma sphere_field_bounded (W : X -> V) :
  norm_class_zero N NV punctured W ->
  exists B : R, 0 < B /\ forall u, S u -> NV (W u) <= B.
Proof.
move=> hW.
have hK : compact [set x : real_norm_metric_space hN | S x].
  exact: (@finite_norm_unit_sphere_compact R X N hN m e
    (@coordinate_basisP R m)).
apply: (norm_class_zero_compact_bounded hNV hK _ hW)=> u hu.
apply/eqP=> h0; move: hu; rewrite /= h0 inner_norm0=> /eqP.
by rewrite eq_sym oner_eq0.
Qed.

(** Source for [dot_left_class_zero]: Federer 3.1.1, p. 209: for a
    function phi continuous on R ~ {0}, [u |-> phi(y . u)] is continuous
    on the open set {u : y . u <> 0}. *)
Lemma dot_left_class_zero (phi : R -> R) (y : X) :
  norm_class_zero abs abs nonzero (fun s : R^o => (phi s : R^o)) ->
  norm_class_zero N abs (fun u => is_true (dot u y != 0))
    (fun u => (phi (dot u y) : R^o)).
Proof.
move=> hphi.
have hInt a : dot a y != 0 ->
    norm_domain_interior N (fun u => is_true (dot u y != 0)) a.
  exact: profile_domain_interior.
have hL0 : norm_class hN hR (fun u => is_true (dot u y != 0))
    (dot_right y) 0.
  apply: norm_class_linear; first exact: hInt.
  exact: dot_right_bounded.
have hL := norm_class_continuous hL0.
have hC := norm_class_zero_composition hL hphi.
by apply: (norm_class_zero_open_restriction _ hInt hC)=> u hu; split.
Qed.

(** Source for [sphere_profile_measurable]: Federer 2.3.2, p. 73, and
    5.2.9, p. 545: u |-> phi(y . u) W(u) on S^(m-1), extended by 0,
    is H^(m-1) measurable. *)
Lemma sphere_profile_measurable (phi : R -> R) (W : X -> V) (y : X) :
  norm_class_zero abs abs nonzero (fun s : R^o => (phi s : R^o)) ->
  norm_class_zero N NV punctured W ->
  is_measure_measurable_function H
    (vtot (sphere_kernel_integrand phi W y)).
Proof.
move=> hphi hW.
pose A := fun u : X => is_true (dot u y != 0).
have ha := @sphere_open_constant_measurable R m (m - 1) R^o abs hR A
  (fun u => (phi (dot u y) : R^o)) (phi 0) (dot_left_class_zero hphi).
have ha' : is_measure_measurable_function H
    (partial_function_total (fun u => (phi (dot u y) : real_line_metric R))).
  apply: (total_scalar_real_measurable hH); apply: ha=> u hu.
  have h0 : dot u y = 0 by apply/eqP; move/negP: hu; rewrite negbK.
  by rewrite h0.
have hW' := @sphere_open_constant_measurable R m (m - 1) V NV hNV punctured
  W (W 0) hW.
have hW'' : is_measure_measurable_function H (vtot W).
  apply: hW'=> u hu.
  by have -> : u = 0 by apply/eqP; move/negP: hu; rewrite negbK.
have hP := measurable_scalar_vector_product hH hVs ha' hW''.
have hC := @measurable_total_cutoff R X Vm H hH S _ (0 : Vm)
  (@euclidean_norm_sphere_hausdorff_measurable R m (m - 1) 1) hP.
move: hC; congr (is_measure_measurable_function _ (partial_function_total _)).
apply: funext=> u; rewrite /sphere_kernel_integrand.
by rewrite [dot y u](inner_symmetric ip).
Qed.

(** Source for [sphere_dominated_integral]: Federer 2.4.12, p. 87:
    a measurable field with a summable majorant has an integral. *)
Lemma sphere_dominated_integral (f : X -> V) (g : X -> R) :
  is_measure_measurable_function H (vtot f) ->
  summable_real_functions H g -> (forall u, NV (f u) <= g u) ->
  exists v : V, is_measure_vector_integral H (vtot f) v.
Proof.
move=> hf [b hb] hB.
have [v [hv _]] := dominated_total_vector_integral_exists hVc hH hVs hf hb hB.
by exists v.
Qed.

Lemma inner_dot_bound (x u : X) : S u -> `|dot x u| <= N x.
Proof.
move=> hu; have h := inner_cauchy ip x u.
by rewrite (_ : N u = 1) // mulr1 in h.
Qed.

(** Source for [sphere_coordinate_field_class_zero]: Federer 3.1.11,
    p. 221: if W is continuous on R^m ~ {0}, so is [u |-> u_i W(u)]. *)
Lemma sphere_coordinate_field_class_zero (W : X -> V) (i : 'I_m) :
  norm_class_zero N NV punctured W ->
  norm_class_zero N NV punctured (fun u => u i *: W u).
Proof.
move=> hW; apply: (norm_class_zero_scalar_product hNV _ hW).
apply: kernel_sphere_coordinate_class_zero=> a ha.
exists (N a); split; first by rewrite inner_norm_gt0.
move=> h hh; apply/negP=> /eqP hah.
have hE : h = - a by rewrite -[RHS]addr0 -hah addKr.
by move: hh; rewrite hE inner_normN ltxx.
Qed.

Variables phi phi' : R -> R.
Hypothesis hphiC :
  norm_class_zero abs abs nonzero (fun s : R^o => (phi s : R^o)).
Hypothesis hphi'C :
  norm_class_zero abs abs nonzero (fun s : R^o => (phi' s : R^o)).
Hypothesis hphiD : forall s, s != 0 ->
  @has_normed_curve_derivative R R^o abs phi s (phi' s).
Hypothesis hphiB : forall rho, 0 <= rho -> exists C, 0 <= C /\
  forall s, `|s| <= rho ->
  `|phi' s| <= C * log_weight s /\
  `|phi s - phi 0| <= C * (`|s| * log_weight s).
Variable W : X -> V.
Hypothesis hW : norm_class_zero N NV punctured W.

(** Source for [sphere_profile_integral]: Federer 5.2.9, p. 545:
    int_{S^(m-1)} phi(y . u) W(u) dH^(m-1) u exists for every y. *)
Lemma sphere_profile_integral (y : X) :
  is_measure_vector_integral H (vtot (sphere_kernel_integrand phi W y))
    (sphere_kernel hNV phi W y).
Proof.
have [B [hB hWB]] := sphere_field_bounded hW.
have hNy := inner_norm_nonnegative ip y.
have [C [hC hCb]] := hphiB hNy.
pose c0 := (`|phi 0| + C * (N y * log_weight (N y))) * B.
have [v hv] : exists v : V, is_measure_vector_integral H
    (vtot (sphere_kernel_integrand phi W y)) v.
  apply: (sphere_dominated_integral (g := cut (fun _ => c0))).
  - exact: sphere_profile_measurable.
  - exact: sphere_constant_summable.
  move=> u; rewrite /sphere_kernel_integrand.
  case: (pselect (S u))=> hu; last by rewrite (real_seminorm_zero hNV.1).
  rewrite (real_seminorm_scale hNV.1) /c0.
  apply: ler_pM; [exact: normr_ge0|exact: real_seminorm_nonnegative hNV.1 _| |
    exact: hWB].
  have hdu := inner_dot_bound y hu.
  have [_ h2] := hCb _ hdu.
  have hM := log_weight_monotone (normr_ge0 _) hdu.
  rewrite log_weight_abs in hM.
  have := ler_wpM2l hC hM.
  have := ler_normD (phi (dot y u) - phi 0) (phi 0).
  rewrite subrK; lra.
by rewrite (sphere_kernelE hv).
Qed.

(** Source for [sphere_profile_partial]: Federer 5.2.11, p. 548, and
    2.4.9, p. 85: for x <> 0,
      D_i [y |-> int phi(y . u) W(u) dH^(m-1) u](x)
        = int phi'(x . u) u_i W(u) dH^(m-1) u,
    the latter integral existing. *)
Theorem sphere_profile_partial (x : X) (i : 'I_m) : x != 0 ->
  is_measure_vector_integral H
    (vtot (sphere_kernel_integrand phi' (fun u => u i *: W u) x))
    (sphere_kernel hNV phi' (fun u => u i *: W u) x) /\
  has_norm_partial_derivative NV (sphere_kernel hNV phi W) x i
    (sphere_kernel hNV phi' (fun u => u i *: W u) x).
Proof.
move=> hx.
have [B [hB hWB]] := sphere_field_bounded hW.
have hNx := inner_norm_nonnegative ip x.
have hrho : 0 <= N x + 1 by lra.
have [C [hC hCb]] := hphiB hrho.
pose K := profile_quotient_constant C (N x + 1).
have hQ := profile_quotient_bound hC hphiD hCb.
have hK : 0 <= K.
  have := normr_ge0 (log (N x + 1)).
  have := normr_ge0 (log (3 * (N x + 1))).
  rewrite /K /profile_quotient_constant=> h1 h2.
  by rewrite mulr_ge0 //; lra.
pose W' := fun u : X => u i *: W u.
have hW' : norm_class_zero N NV punctured W'.
  exact: sphere_coordinate_field_class_zero.
have [d hd] : exists d : V, is_measure_vector_integral H
    (vtot (sphere_kernel_integrand phi' W' x)) d.
  apply: (sphere_dominated_integral
    (g := fun u => C * B * cut (fun u => log_weight (dot x u)) u)).
  - exact: sphere_profile_measurable.
  - by have := summable_real_scale hH (C * B) (sphere_log_weight_summable hx).
  move=> u; rewrite /sphere_kernel_integrand.
  case: (pselect (S u))=> hu; last by rewrite (real_seminorm_zero hNV.1) mulr0.
  rewrite /W' !(real_seminorm_scale hNV.1).
  have hxu : `|dot x u| <= N x + 1.
    by have := inner_dot_bound x hu; lra.
  have [h1 _] := hCb _ hxu.
  have hui : `|u i| <= 1.
    by have := euclidean_coordinate_norm_bound i u; rewrite (_ : N u = 1).
  have hL := log_weight_ge1 (dot x u).
  have hWu := hWB u hu.
  have h0 := real_seminorm_nonnegative hNV.1 (W u).
  have hp : `|u i| * NV (W u) <= B.
    by rewrite -[B]mul1r; apply: ler_pM.
  apply: (le_trans (ler_wpM2l (normr_ge0 _) hp)).
  by rewrite mulrAC ler_wpM2r // ltW.
have hdE := sphere_kernelE hd.
rewrite /W' hdE in hd *.
split=> //.
apply: (dominated_parametric_partial hH (r := 1)
  (g := fun u => K * B * cut (fun u => log_weight (dot x u)) u)
  (Psi := fun y => sphere_kernel_integrand phi W y)).
- exact: ltr01.
- by move=> t _; exact: sphere_profile_integral.
- exact: hd.
- by have := summable_real_scale hH (K * B) (sphere_log_weight_summable hx).
rewrite /measure_almost_everywhere.
apply: (measure_null_subset hH _ (sphere_hyperplane_null hx))=> u hu.
apply: contrapT=> hZ; apply: hu; rewrite /=.
case: (pselect (S u))=> hS; last first.
  have hz (F : R -> R) (G : X -> V) z : sphere_kernel_integrand F G z u = 0.
    by rewrite /sphere_kernel_integrand; case: (pselect (S u)).
  have hgz : (if pselect (S u) then log_weight (dot x u) else 0) = 0.
    by case: (pselect (S u)).
  split.
    move=> t _; rewrite !hz ?hgz subrr scaler0 subr0.
    by rewrite (real_seminorm_zero hNV.1) /= mulr0.
  move=> eps heps; exists 1; split; first exact: ltr01.
  by move=> t _; rewrite !hz subrr scaler0 subrr (real_seminorm_zero hNV.1).
have hT (F : R -> R) (G : X -> V) z :
    sphere_kernel_integrand F G z u = F (dot z u) *: G u.
  by rewrite /sphere_kernel_integrand; case: (pselect (S u)).
have hgT : (if pselect (S u) then log_weight (dot x u) else 0) =
    log_weight (dot x u) by case: (pselect (S u)).
have ha : dot x u != 0 by apply/eqP=> h0; apply: hZ.
have hdot t : dot (x + t *: e i) u = dot x u + t * u i.
  rewrite (bilDl (inner_bilinear ip)) (bilZl (inner_bilinear ip)).
  by rewrite (inner_symmetric ip (e i)) euclidean_inner_basis.
have hui : `|u i| <= 1.
  by have := euclidean_coordinate_norm_bound i u; rewrite (_ : N u = 1).
have hQuot t : t^-1 *: (phi (dot (x + t *: e i) u) *: W u -
    phi (dot x u) *: W u) - phi' (dot x u) *: (u i *: W u) =
  (t^-1 * (phi (dot x u + t * u i) - phi (dot x u)) -
    u i * phi' (dot x u)) *: W u.
  by rewrite hdot -scalerBl scalerA scalerA -scalerBl [phi' _ * _]mulrC.
split.
  move=> t /andP [ht0 ht1].
  rewrite !hT ?hgT /= hQuot (real_seminorm_scale hNV.1).
  have ht : t != 0 by rewrite -normr_gt0.
  have hat : `|dot x u| + `|t| <= N x + 1.
    by have := inner_dot_bound x hS; lra.
  have hq := hQ (dot x u) (u i) t ha hui ht hat.
  have hWu := hWB u hS.
  have h0 := real_seminorm_nonnegative hNV.1 (W u).
  by rewrite -/K mulrAC; apply: ler_pM=> //.
(* the partial derivative of y |-> phi(y . u) W(u) at x *)
have -> : (sphere_kernel_integrand phi W)^~ u =
    (fun y => phi (dot y u) *: W u) by apply: funext=> y; exact: hT.
rewrite hT.
have hs : has_real_curve_derivative (fun tau => dot x u + tau * u i) 0 (u i).
  apply/scalar_normed_curve_derivative.
  exact: (@affine_normed_curve_derivative R R^o abs hR (dot x u) (u i) 0).
have hd0 : @has_normed_curve_derivative R R^o abs phi (dot x u + 0 * u i)
    (phi' (dot x u)) by rewrite mul0r addr0; exact: hphiD.
have hc := normed_curve_derivative_compose hR hs hd0.
have hlim := punctured_limit_scale_vector hNV (W u) hc.
move=> eps heps; have [d0 [hd0' hb]] := hlim eps heps.
exists d0; split=> // t ht.
have := hb t ht.
congr (_ < _); congr (NV (_ - _)).
  rewrite hdot -scalerBl scalerA add0r mul0r addr0.
  by congr (_ *: _); rewrite mulrC.
by rewrite scalerA [phi' _ * _]mulrC.
Qed.
End SphereProfileDerivative.
