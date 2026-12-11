(** Federer (1969), 4.5.8, pp. 481-482: existence of
    S(Y_{n+1} ^ p^# phi) = Q(f_phi o p), where
    Q = S restricted DY_1 ^ ... ^ DY_n ^ Y_{n+1} and
    f_phi(y) = <e_1 ^ ... ^ e_n, phi(y)>.  If p_# ||Q|| is a Radon
    measure, then ||Q|| p^{-1}(K) < oo for every compact K in R^n
    (p. 481), so the bounded continuous function f_phi o p, which
    vanishes off p^{-1}(spt phi), is ||Q|| summable, and
    |Q(f_phi o p)| <= sup ||phi|| ||Q|| p^{-1}(spt phi).  Supplied
    proof detail of "the existence of T(phi) = lim T_j(phi)", p. 481. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws RealMetricBackground InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates AlternatingForms ExteriorGrading RealFunctionalNormUP
  ContinuousDualUP CurrentCoefficientNorms CurrentCoefficientCompleteness
  CurrentMultivectorDual MultivectorDualUP MultivectorDualSealed
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP WeakEvaluationTopologyUP
  WeakEvaluationMeasurableCoordinates VectorDaniellRationalSpan
  MeasurableVariableDualPairing RealTotalMeasurabilityProjection
  CurrentZeroCovectorMaps CompactScalarVectorIdentification
  NormBoundedLinearTopology NormFiniteLinearBound MeasureUP
  MeasureFiniteClosure RadonMeasureUP PartialFunctionUP MeasureAlmostBasic
  PartialFunctionBasic PartialFunctionPreimages MeasurableFunctionUP
  ExtendedRealOrderTopology MeasureIntegralUP SummableRealFunctionUP
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureExtendedCharacteristicIntegral SlicePropertiesFlatSummable
  SummableRealArithmetic VectorDaniellPairingMeasurability
  ContinuousVectorFamily CompactSupportFunctionUP
  CompactContinuousVectorFields SmoothTestEvaluation
  DistributionVariationDomain DistributionSubspaceTestValues
  NormalTopSlab NormalTopSlabForm NormalTopForms NormalTopStatement
  NormalTopFunctional
  NormalTopCoefficient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopIntegrable.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R (n + 1)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation rep m :=
  (@is_integration_representable_current R h2 (n + 1) m setT hU).
Local Notation ed m := (@MultivectorDual.evaluation R X m).
Local Notation zf := (@current_scalar_zero_form R (n + 1)).
Local Notation NY0 := (@current_form_comass R h2 (n + 1) 0).
Local Notation hNY0 := (@current_form_comass_real_norm R h2 (n + 1) 0).
Local Notation hDual0 :=
  (@current_multivector_continuous_dual R h2 (n + 1) 0).
Local Notation DN0 := (@current_vector_mass R h2 (n + 1) 0).
Local Notation Z := (R_n R n).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation ZT := (real_norm_metric_space hNZ).
Local Notation A := (A_m Z R^o n).
Local Notation NA := (@current_form_comass R h2 n n).
Local Notation hNA := (@current_form_comass_real_norm R h2 n n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation E := (@current_smooth_space R h2 n setT hV n).
Local Notation ev := (@current_smooth_value R h2 n setT hV n).
Local Notation hE := (@current_smooth_space_laws R h2 n setT hV n).
Local Notation DT := (@current_test_space R h2 n setT hV n).
Local Notation VT := (set_type (setT : set ZT)).
Local Notation dvalues :=
  (@distribution_domain_values R ZT setT A DT (smooth_test_values_hom hE)).
Local Notation p := (@normal_top_projection R n).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation point := (@normal_top_point R n).

(** Source for [normal_top_density_represented]: the density of a
    representable current is the normalised density of 4.1.5, p. 350,
    and 4.1.7, p. 357, used in Federer 4.5.8, p. 481.  Supporting
    lemma. *)
Lemma normal_top_density_represented m (P : C m) (hP : rep m P) :
  normal_top_density P =
  @NormalisedCurrent.auxiliary_density R h2 (n + 1) m setT hU P hP.
Proof.
rewrite /normal_top_density; case: pselect => [hQ|//].
by rewrite (Prop_irrelevance hQ hP).
Qed.

(** Source for [normal_top_cylinder]: the set p^{-1}(K) of R^{n+1} for a
    subset K of R^n, Federer 4.5.8, p. 481 ("mu[p^{-1}(K)]").
    Definition. *)
Definition normal_top_cylinder (K : set VT) : set UT :=
  (fun x : UT => (p (set_val x) : ZT)) @^-1` (set_val @` K).

(** Source for [normal_top_lower_continuous]: the map p, restricted to
    the domain R^{n+1}, is continuous, Federer 4.5.8, p. 481 (p is
    linear, 1.1.2).  Supporting lemma. *)
Lemma normal_top_lower_continuous :
  continuous (fun x : UT => (p (set_val x) : ZT)).
Proof.
have hp := @norm_bounded_linear_continuous R X Z NX NZ hNX hNZ p
  (norm_finite_linear_bounded hNX hNZ (@coordinate_basisP R (n + 1)) p).
move=> x; apply: continuous_comp; last exact: hp.
exact: initial_continuous.
Qed.

Variables (Q : C 0) (hQ : rep 0 Q).
Hypothesis hRadon :
  is_radon_measure (normal_top_image (normal_top_variation Q)).

Local Notation rho :=
  (@NormalisedCurrent.measure R h2 (n + 1) 0 setT hU Q hQ).
Local Notation xi :=
  (@NormalisedCurrent.auxiliary_density R h2 (n + 1) 0 setT hU Q hQ).
Local Notation hL := (@NormalisedCurrent.laws R h2 (n + 1) 0 setT hU Q hQ).

(** Source for [normal_top_cylinder_compact_image]: for compact K in
    R^n the set p^{-1}(K) has finite ||Q|| measure, because p_# ||Q||
    is a Radon measure, Federer 4.5.8, p. 481 ("mu[p^{-1}(K)] < oo for
    every compact K").  Supporting lemma. *)
Lemma normal_top_cylinder_finite (K : set VT) : compact K ->
  compact (set_val @` K : set ZT) /\
  (normal_top_variation Q (normal_top_cylinder K) < +oo)%E.
Proof.
move=> hK.
have hKc : compact (set_val @` K : set ZT).
  apply: continuous_compact hK; apply: continuous_subspaceT => x.
  exact: initial_continuous.
split; first exact: hKc.
exact: (radon_compact_finite hRadon hKc).
Qed.

(** Source for [normal_top_cylinder_measurable]: p^{-1}(K) is closed,
    hence ||Q|| measurable, for compact K, Federer 4.5.8, p. 481
    (2.2.3, p. 61, and the Radon measure ||Q|| of 4.1.5, p. 350).
    Supporting lemma. *)
Lemma normal_top_cylinder_measurable (K : set VT) : compact K ->
  measure_measurable rho (normal_top_cylinder K).
Proof.
move=> hK.
have [hKc _] := normal_top_cylinder_finite hK.
have hBase := normalised_distribution_representation_laws hL.
have hr := distribution_representation_radon hBase.
have hClosed : closed (set_val @` K : set ZT).
  exact: (compact_closed (radon_hausdorff hRadon) hKc).
have hOpen :=
  (continuousP _).1 normal_top_lower_continuous _ (closed_openC hClosed).
have -> : normal_top_cylinder K = ~` ((fun x : UT => (p (set_val x) : ZT))
    @^-1` ~` (set_val @` K)).
  by rewrite preimage_setC setCK.
apply: measure_measurable_complement.
exact: (radon_open_measurable hr hOpen).
Qed.

(** Source for [normal_top_pairing_integral]: for phi in D^n(R^n) with
    ||phi(y)|| <= B, the function <Q->(x), f_phi(p(x))> is ||Q||
    summable and |Q(f_phi o p)| <= B ||Q|| p^{-1}(spt ||phi||); this is
    the existence of S(Y_{n+1} ^ p^# phi) in Federer 4.5.8, pp. 481-482,
    from mu[p^{-1}(K)] < oo (p. 481) and 4.1.5, p. 350.  Supplied proof
    detail. *)
Theorem normal_top_pairing_integral (phi : DT) (B : R) :
  0 <= B -> (forall v, NA (dvalues phi v) <= B) ->
  exists c : R, is_measure_integral (normal_top_variation Q)
    (real_total_integrand (fun x : UT => ed 0 (normal_top_density Q x)
      (zf (coef phi (p (set_val x)))))) c%:E /\
  `|c| <= B * fine (normal_top_variation Q (normal_top_cylinder
    (real_function_support (fun v : VT => NA (dvalues phi v))))).
Proof.
move=> hB0 hB.
rewrite (normal_top_variation_represented hQ).
rewrite (normal_top_density_represented hQ).
pose K := real_function_support (fun v : VT => NA (dvalues phi v)).
have hK : compact K := (@smooth_test_original_continuous_field R Z A NZ NA
  hNZ hNA setT E ev hE phi).2.
have [_ hfin] := normal_top_cylinder_finite hK.
rewrite (normal_top_variation_represented hQ) in hfin.
have hS := normal_top_cylinder_measurable hK.
pose S := normal_top_cylinder K.
have hBase := normalised_distribution_representation_laws hL.
have hm := distribution_representation_measure hBase.
have hr := distribution_representation_radon hBase.
pose s := @CharacteristicFunction.value R UT S.
have hs := @CharacteristicFunction.laws R UT S.
have hfn : rho S \is a fin_num.
  by rewrite ge0_fin_numE ?(measure_nonnegative hm).
have hG : is_measure_integral rho (real_total_integrand (fun x => B * s x))
    (B * fine (rho S))%:E.
  apply: real_total_integral_scale; first exact: hm.
  rewrite slice_real_total_integrandE fineK //.
  have hch := measure_total_characteristic_integral hm hs hS.
  exact hch.
have hW := distribution_representation_weak_measurable hBase.
have hXi := @weak_evaluation_measurable_coordinates _ _ _ _ _ _ _ _ hm _ hW.
have hDN := real_total_measurability_projection hm
  (normalised_distribution_density_norm_measurable hL).
have [F hF] := rational_dense_subspace_exists
  (@current_form_separable R h2 (n + 1) 0).
pose k x : Hom (A_m X R^o 0) R^o := ed 0 (xi x).
have hk x y : `|k x y| <= DN0 (xi x) * NY0 y.
  exact: (real_functional_norm_bound (continuous_dual_norm_laws hDual0 (xi x))
    y).
have hC x : 0 <= DN0 (xi x).
  exact: (real_functional_norm_nonnegative
    (continuous_dual_norm_laws hDual0 (xi x))).
have hZero : continuous
    (fun c : real_line_metric R => (zf c : real_norm_metric_space hNY0)).
  have hBound := @norm_bounded_linear_continuous R R^o (A_m X R^o 0)
    (fun c : R^o => `|c|) NY0 (@scalar_absolute_value_norm R) hNY0 zf
    (@current_scalar_zero_form_bounded R h2 (n + 1)).
  move=> c; exact: (continuous_comp
    (@real_scalar_norm_identity_continuous R c) (hBound c)).
pose eta (x : UT) := zf (coef phi (p (set_val x))).
have hEtaC : continuous (eta : UT -> real_norm_metric_space hNY0).
  move=> x.
  have h3 := continuous_comp (@normal_top_lower_continuous x)
    (@normal_top_coefficient_continuous R h2 n phi (p (set_val x))).
  exact: (continuous_comp h3 (hZero _)).
have hEta : is_measure_measurable_function rho
    (partial_function_total (eta : UT -> real_norm_metric_space hNY0)).
  constructor.
  - rewrite partial_function_total_domain.
    exact: measure_almost_everywhere_true hm.
  - move=> V hV; rewrite partial_function_total_preimage.
    exact: (radon_open_measurable hr ((continuousP _).1 hEtaC V hV)).
have hFm := @measurable_variable_dual_pairing R UT (A_m X R^o 0) NY0 hNY0 F
  hF rho hm k (fun x => DN0 (xi x)) hC hk hDN eta (fun y _ => hXi y) hEta.
have hbound x : `|ed 0 (xi x) (eta x)| <= B * s x.
  case: (pselect (S x)) => hx.
  - rewrite /s (characteristic_on_set hs hx) mulr1.
    apply: le_trans (hk x (eta x)) _.
    rewrite /eta current_zero_form_coefficient_norm.
    rewrite current_scalar_zero_form_inverse.
    have h1 := normalised_distribution_density_unit_bound hL x.
    apply: le_trans (ler_wpM2r (normr_ge0 _) h1) _; rewrite mul1r.
    apply: le_trans (normal_top_coefficient_bound phi (p (set_val x))) _.
    exact: hB.
  - rewrite /s (characteristic_off_set hs hx) mulr0.
    have hz : coef phi (p (set_val x)) = 0.
      apply: normal_top_coefficient_support => hKx; apply: hx.
      by exists (point (p (set_val x))).
    by rewrite /eta hz !linear0 normr0.
have [c [hc hcB]] := real_total_dominated_integral hm hFm hG hbound.
by exists c.
Qed.

End NormalTopIntegrable.
