(** Federer (1969), 4.5.8, pp. 481-482: the passage to the limit
    j -> oo in "(dT)(psi) = lim (dT_j)(psi) = [(dS) restricted Y_{n+1}
    - S restricted DY_{n+1}] p^# psi", with n = d + 1.
    Let Q = S restricted DY_1 ^ ... ^ DY_n ^ Y_{n+1}, P1 = (dS)
    restricted Y_{n+1}, P2 = S restricted DY_{n+1}, and let T be the
    current of [federer_4_5_8_exists].  Suppose that for j = 1, 2, ...
    there are test forms g_j in D^0(R^{n+1}) and theta_j, omega_j in
    D^d(R^{n+1}) with g_j(x) = b_j(x) f_{d psi}(p(x)),
    theta_j(x) = b_j(x) (p^# psi)(x), omega_j(x) = c_j(x) (p^# psi)(x),
    where |b_j| <= 1, b_j(x) = 1 and c_j(x) = 0 for large j, |c_j| <= C,
    and Q(g_j) = P1(theta_j) - P2(theta_j) - P2(omega_j).  (In the proof
    b_j = beta_j o Y_{n+1}, c_j = Y_{n+1} (beta_j' o Y_{n+1}), and the
    identity is d(S_j restricted Y_{n+1}) evaluated at theta_j.)  Then
    T(d psi) = [P1](p^# psi) - [P2](p^# psi), by bounded convergence
    (NormalTopCylinderLimit.v).  Supplied proof detail. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws RealMetricBackground InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  AlternatingForms CurrentCoefficientNorms MultivectorDualUP
  MultivectorDualSealed CurrentDomain CurrentSpaces CurrentEvaluation
  CurrentBoundary CurrentTestExteriorDerivative CurrentIntegrationCriterion
  NormalisedCurrentSealed NormalCurrentsUP MeasureUP RadonMeasureUP
  MeasureIntegralUP SummableRealFunctionUP FunctionLatticeUP
  CompactSupportFunctionUP
  ContinuousVectorFamily CompactContinuousVectorFields SmoothTestEvaluation
  DistributionVariationDomain DistributionSubspaceTestValues
  CurrentZeroCovectorMaps CompactScalarVectorIdentification
  NormBoundedLinearTopology ExtendedRealOrderTopology ExtendedRealOrderLimit
  NormalTopSlab NormalTopSlabForm NormalTopForms NormalTopStatement
  NormalTopFunctional NormalTopCoefficient NormalTopIntegrable
  NormalTopGauge NormalTopCylinderLimit NormalTopPullbackField
  NormalTopBoundaryValue.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [normal_top_real_limit]: if (u_j) converges to the real
    a in the extended real line, then |u_j - a| < e for large j (2.1.1,
    p. 51), used for the limits of Federer 4.5.8, pp. 481-482.
    Supporting lemma. *)
Lemma normal_top_real_limit (R : realType) (u : nat -> R) (a e : R) :
  extended_order_limit (fun j => (u j)%:E) a%:E -> 0 < e ->
  exists N, forall j, (N <= j)%N -> `|u j - a| < e.
Proof.
move=> [hlo hup] he.
have hl : ((a - e)%:E < a%:E)%E by rewrite lte_fin ltrBlDr ltrDl.
have hr : (a%:E < (a + e)%:E)%E by rewrite lte_fin ltrDl.
have [N1 hN1] := hlo _ hl.
have [N2 hN2] := hup _ hr.
exists (maxn N1 N2) => j hj.
have h1 := hN1 j (leq_trans (leq_maxl _ _) hj).
have h2' := hN2 j (leq_trans (leq_maxr _ _) hj).
rewrite lte_fin in h1; rewrite lte_fin in h2'.
by rewrite ltr_norml; apply/andP; split; lra.
Qed.

Section NormalTopBoundaryLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation X := (R_n R (n + 1)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation ed m := (@MultivectorDual.evaluation R X m).
Local Notation zf := (@current_scalar_zero_form R (n + 1)).
Local Notation NY0 := (@current_form_comass R h2 (n + 1) 0).
Local Notation hNY0 := (@current_form_comass_real_norm R h2 (n + 1) 0).
Local Notation hEX m := (@current_smooth_space_laws R h2 (n + 1) setT hU m).
Local Notation DTX m := (@current_test_space R h2 (n + 1) setT hU m).
Local Notation dvaluesX m := (@distribution_domain_values R XT setT
  (A_m X R^o m) (DTX m) (smooth_test_values_hom (hEX m))).
Local Notation actionX m := (@current_value R h2 (n + 1) setT hU m).
Local Notation Z := (R_n R n).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation ZT := (real_norm_metric_space hNZ).
Local Notation VT := (set_type (setT : set ZT)).
Local Notation A := (A_m Z R^o n).
Local Notation NA := (@current_form_comass R h2 n n).
Local Notation hNA := (@current_form_comass_real_norm R h2 n n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation E := (@current_smooth_space R h2 n setT hV n).
Local Notation ev := (@current_smooth_value R h2 n setT hV n).
Local Notation hE := (@current_smooth_space_laws R h2 n setT hV n).
Local Notation DT := (@current_test_space R h2 n setT hV n).
Local Notation dvalues :=
  (@distribution_domain_values R ZT setT A DT (smooth_test_values_hom hE)).
Local Notation DTd := (@current_test_space R h2 n setT hV d).
Local Notation CB := (@current_space R h2 n setT hV n).
Local Notation action := (@current_value R h2 n setT hV n).
Local Notation dtest := (@current_test_exterior_derivative R h2 n d setT hV).
Local Notation Kplus :=
  (positive_function_lattice (@compactly_supported_continuous_functions R VT)).
Local Notation p := (@normal_top_projection R n).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation point := (@normal_top_point R n).
Local Notation field := (@normal_top_pullback_field R h2 n d).

Variable S : C n.
Hypothesis hS : @is_locally_normal_current R h2 (n + 1) setT hU n S.
Hypothesis hRadon : @normal_top_radon_hypotheses R h2 n S.
Local Notation Q := (normal_top_lower_current S).
Local Notation P1 := (normal_top_boundary_current S).
Local Notation P2 := (normal_top_last_current S).

(** Source for [normal_top_lower_limit]: Q(g_j) -> T(phi) for test
    0-forms g_j with g_j(x) = b_j(x) f_phi(p(x)), |b_j| <= 1 and
    b_j(x) = 1 for large j, Federer 4.5.8, pp. 481-482
    ("T(phi) = lim T_j(phi)").  Supplied proof detail. *)
Lemma normal_top_lower_limit (T : CB) (phi : DT) (g : nat -> DTX 0)
    (b : nat -> UT -> R) :
  is_measure_integral (normal_top_variation Q)
    (real_total_integrand (fun x : UT => ed 0 (normal_top_density Q x)
      (zf (coef phi (p (set_val x)))))) (action T phi)%:E ->
  (forall j x, dvaluesX 0 (g j) x = b j x *: zf (coef phi (p (set_val x)))) ->
  (forall j x, `|b j x| <= 1) ->
  (forall x, exists N, forall j, (N <= j)%N -> b j x = 1) ->
  extended_order_limit (fun j => (actionX 0 Q (g j))%:E) (action T phi)%:E.
Proof.
move=> hT hg hb hb1.
have [hSr _] := hS; have [hR _ _] := hRadon.
have hQ := normal_top_lower_represented hSr.
have hField := @smooth_test_original_continuous_field R Z A NZ NA hNZ hNA
  setT E ev hE phi.
have hKp : Kplus (fun v => NA (dvalues phi v)).
  split; first exact: (@compact_continuous_vector_field_norm R VT A NA hNA
    (dvalues phi) hField).
  by move=> v; exact: (real_seminorm_nonnegative hNA.1).
have [hs _] := normal_top_kplus_sup hKp.
pose B := sup (range (fun v => NA (dvalues phi v))).
have hZero : continuous
    (fun c : real_line_metric R => (zf c : real_norm_metric_space hNY0)).
  have hBound := @norm_bounded_linear_continuous R R^o (A_m X R^o 0)
    (fun c : R^o => `|c|) NY0 (@scalar_absolute_value_norm R) hNY0 zf
    (@current_scalar_zero_form_bounded R h2 (n + 1)).
  move=> c; exact: (continuous_comp
    (@real_scalar_norm_identity_continuous R c) (hBound c)).
have hEtaC : continuous ((fun x : UT => zf (coef phi (p (set_val x))))
    : UT -> real_norm_metric_space hNY0).
  move=> x.
  have h3 := continuous_comp (@normal_top_lower_continuous R n x)
    (@normal_top_coefficient_continuous R h2 n phi (p (set_val x))).
  exact: (continuous_comp h3 (hZero _)).
have hEtaB (x : UT) : NY0 (zf (coef phi (p (set_val x)))) <= B.
  rewrite current_zero_form_coefficient_norm current_scalar_zero_form_inverse.
  apply: le_trans (normal_top_coefficient_bound phi (p (set_val x))) _.
  by apply: ub_le_sup; [exact: hs.2 | eexists].
have hEta0 x : ~ normal_top_cylinder
    (real_function_support (fun v : VT => NA (dvalues phi v))) x ->
    zf (coef phi (p (set_val x))) = 0.
  move=> hx; suff -> : coef phi (p (set_val x)) = 0 by rewrite linear0.
  apply: normal_top_coefficient_support => hKx; apply: hx.
  by exists (point (p (set_val x))).
have := @normal_top_cutoff_limit R h2 n 0 Q hQ hR _ _ B hKp.1.2 hEtaC hEtaB
  hEta0 g b 1 1 (action T phi) ler01 hg hb hb1 hT.
by rewrite mul1r.
Qed.

End NormalTopBoundaryLimit.
