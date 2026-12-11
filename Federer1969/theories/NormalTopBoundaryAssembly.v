(** Federer (1969), 4.5.8, pp. 481-482: "(dT)(psi) = lim (dT_j)(psi)
    = [(dS) restricted Y_{n+1} - S restricted DY_{n+1}] p^# psi", with
    n = d + 1: the assembly of the four limits j -> oo of
    NormalTopBoundaryLimit.v and NormalTopCylinderLimit.v.  Given the
    cutoff test forms g_j, theta_j, omega_j described there and the
    identity Q(g_j) = P1(theta_j) - P2(theta_j) - P2(omega_j) for every
    j, T(d psi) = [P1](p^# psi) - [P2](p^# psi).  Supplied proof
    detail. *)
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
  NormalTopBoundaryValue NormalTopBoundaryLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopBoundaryAssembly.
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

Local Notation pairing phi :=
  (real_total_integrand (fun x : UT => ed 0 (normal_top_density Q x)
    (zf (coef phi (p (set_val x)))))).

(** Source for [normal_top_boundary_from_cutoffs]: "(dT)(psi) =
    lim_{j -> oo} (dT_j)(psi) = [(dS) restricted Y_{n+1} - S restricted
    DY_{n+1}] p^# psi for psi in D^{n-1}(R^n)", Federer 4.5.8, p. 482,
    from the identities at the cutoffs b_j = beta_j o Y_{n+1}, with
    c_j = Y_{n+1} (beta_j' o Y_{n+1}) for the term of
    S restricted (beta_j' o Y_{n+1}) DY_{n+1} (p. 481).  Supplied proof
    detail. *)
Lemma normal_top_boundary_from_cutoffs (T : CB) (psi : DTd)
    (g : nat -> DTX 0) (theta omega : nat -> DTX d) (b c : nat -> UT -> R)
    (C0 : R) :
  (forall phi : DT, is_measure_integral (normal_top_variation Q)
    (pairing phi) (action T phi)%:E) ->
  0 <= C0 ->
  (forall j x, dvaluesX 0 (g j) x =
    b j x *: zf (coef (dtest psi) (p (set_val x)))) ->
  (forall j x, dvaluesX d (theta j) x = b j x *: field psi x) ->
  (forall j x, dvaluesX d (omega j) x = c j x *: field psi x) ->
  (forall j x, `|b j x| <= 1) ->
  (forall x, exists N, forall j, (N <= j)%N -> b j x = 1) ->
  (forall j x, `|c j x| <= C0) ->
  (forall x, exists N, forall j, (N <= j)%N -> c j x = 0) ->
  (forall j, actionX 0 Q (g j) = actionX d P1 (theta j) -
    actionX d P2 (theta j) - actionX d P2 (omega j)) ->
  action T (dtest psi) = normal_top_boundary_side S psi.
Proof.
move=> hT hC0 hg hth hom hb hb1 hc hc0 hid.
have [h1 h2' i1 i2] := normal_top_boundary_side_integrals psi hS hRadon.
have [_ hR2 hR1] := hRadon.
have [B [_ hB]] := normal_top_pullback_field_bounded psi.
have hK := @normal_top_pullback_support_compact R h2 n d psi.
have hFc := @normal_top_pullback_field_continuous R h2 n d psi.
have hF0 := @normal_top_pullback_field_zero R h2 n d psi.
have L0 := normal_top_lower_limit hS hRadon (hT (dtest psi)) hg hb hb1.
have L1 := @normal_top_cutoff_limit R h2 n d P1 h1 hR1 _ _ B hK hFc hB hF0
  theta b 1 1 _ ler01 hth hb hb1 i1.
have L2 := @normal_top_cutoff_limit R h2 n d P2 h2' hR2 _ _ B hK hFc hB hF0
  theta b 1 1 _ ler01 hth hb hb1 i2.
have L3 := @normal_top_cutoff_limit R h2 n d P2 h2' hR2 _ _ B hK hFc hB hF0
  omega c C0 0 _ hC0 hom hc hc0 i2.
rewrite /normal_top_boundary_side.
set aT := action T (dtest psi) in L0 *.
set a1 := normal_top_form_value P1 (field psi) in L1 *.
set a2 := normal_top_form_value P2 (field psi) in L2 L3 *.
have hk e : 0 < e -> `|aT - (a1 - a2)| < 4 * e.
  move=> he.
  have [N0 hN0] := normal_top_real_limit L0 he.
  have [N1 hN1] := normal_top_real_limit L1 he.
  have [N2 hN2] := normal_top_real_limit L2 he.
  have [N3 hN3] := normal_top_real_limit L3 he.
  pose j := maxn (maxn N0 N1) (maxn N2 N3).
  have hj0 : (N0 <= j)%N by rewrite !leq_max leqnn.
  have hj1 : (N1 <= j)%N by rewrite !leq_max leqnn !orbT.
  have hj2 : (N2 <= j)%N by rewrite !leq_max leqnn !orbT.
  have hj3 : (N3 <= j)%N by rewrite !leq_max leqnn !orbT.
  move: (hN0 j hj0) (hN1 j hj1) (hN2 j hj2) (hN3 j hj3).
  rewrite hid !ltr_norml => /andP[u0 v0] /andP[u1 v1] /andP[u2 v2]
    /andP[u3 v3].
  by apply/andP; split; lra.
have hd : 0 <= `|aT - (a1 - a2)| := normr_ge0 _.
case: (eqVneq `|aT - (a1 - a2)| 0) => [hz|hnz].
  by apply/eqP; rewrite -subr_eq0 -normr_eq0 hz.
have hpos : 0 < `|aT - (a1 - a2)| / 4.
  by rewrite divr_gt0 // lt_neqAle eq_sym hnz hd.
have := hk _ hpos; lra.
Qed.

End NormalTopBoundaryAssembly.
