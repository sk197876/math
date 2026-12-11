(** Federer (1969), 4.5.8, p. 481, with 4.1.7, pp. 356-358: the
    variation of a current multiplied by a bounded Baire scalar
    function.  If P is representable by integration and P' acts as
    P'(psi) = P(psi') with psi'(x) = g(x) psi(x), then P' is
    representable and ||P'|| = ||P|| restricted |g| (2.4.10, p. 85).
    The case P' = P restricted beta, beta in D^0(R^{n+1}), gives
    ||<S,p,y> restricted beta|| = |beta| ||<S,p,y>||, used for the
    integrability of y |-> ||<S,p,y>||(|Y_{n+1}| ...) behind "gamma(x)
    = <S,p,x>(Y_{n+1})".  Supplied proof detail. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading
  AlternatingForms CurrentCoefficientNorms CurrentDomain CurrentSpaces
  CurrentMultivectorDual MultivectorDualUP MultivectorDualSealed
  CurrentIntegrationCriterion NormalisedCurrentSealed OpenCurrentDensityUP
  CurrentMeasurableMultiplierUP CurrentMeasurableMultiplierSealed
  CurrentMeasurableMultiplierRepresentation
  CurrentMeasurableRestriction LocalUniquenessExample
  CurrentRepresentedDensityVariation DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP DistributionIntegralFieldUP
  BaireFunctions BoundedBaireFieldLocalIntegral MeasureUP MeasureAlmostUP
  MeasureAlmostBasic MeasureDensityUP MeasureDensity MeasureDensityTransfer
  MeasureIntegralUP SummableRealFunctionUP DistributionVariationDomain
  SmoothTestEvaluation SmoothTestSpaces CurrentTestFormProduct
  CurrentContraction RadonDaniellCurrent CompactSupportFunctionUP
  CompactSupportUniformBound CompactScalarVectorIdentification
  AlternatingZero RealMetricBackground MapSliceLocalFlat NormalTopSlabForm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopScalarVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R (n + 1)).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation C := (@current_space R h2 (n + 1) setT hU m).
Local Notation DT := (@current_test_space R h2 (n + 1) setT hU m).
Local Notation tval := (@current_test_value R h2 (n + 1) setT hU m).
Local Notation action := (@current_value R h2 (n + 1) setT hU m).
Local Notation rep :=
  (@is_integration_representable_current R h2 (n + 1) m setT hU).
Local Notation var P hP :=
  (@NormalisedCurrent.measure R h2 (n + 1) m setT hU P hP).
Local Notation VN := (@current_vector_mass R h2 (n + 1) m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 (n + 1) m).
Local Notation SN := (@scalar_absolute_value_norm R).
Local Notation ed := (@MultivectorDual.evaluation R X m).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1)))).
Local Notation dv := (@distribution_domain_values R XT setT (A_m X R^o m) DT
  (smooth_test_values_hom (@current_smooth_space_laws R h2 (n + 1) setT hU m))).

(** Source for [normal_top_multiplier_variation]: for P representable
    by integration with ||P|| ^ eta = P (4.1.7, p. 357) and a bounded
    Baire function g, a current P' with P'(psi) = P(g psi) is
    represented by ||P|| ^ (g eta), hence ||P'|| = ||P|| restricted |g|
    (4.1.7, p. 358, and 2.4.10, p. 85), since ||eta|| = 1 almost
    everywhere; as used for ||<S,p,y> restricted beta|| in Federer 4.5.8,
    p. 481.  Supporting lemma (supplied proof detail). *)
Lemma normal_top_multiplier_variation (P P' : C) (hP : rep P)
    (g : UT -> R) (M : R) :
  @is_baire_function R UT (real_norm_metric_space SN)
    (fun x => (g x : R^o)) -> 0 <= M -> (forall x, `|g x| <= M) ->
  (forall psi : DT, exists psi' : DT, action P' psi = action P psi' /\
    forall x : UT, tval psi' (set_val x) = g x *: tval psi (set_val x)) ->
  exists hP' : rep P', is_measure_density (var P hP)
    (real_total_integrand (fun x => `|g x|)) (var P' hP').
Proof.
move=> hBaire hM hb hAct.
pose hOriginal := @NormalisedCurrent.laws R h2 (n + 1) m setT hU P hP.
pose hBase := normalised_distribution_representation_laws hOriginal.
pose mu := var P hP.
pose eta := @NormalisedCurrent.auxiliary_density R h2 (n + 1) m setT hU P hP.
have hm := distribution_representation_measure hBase.
have hr := distribution_representation_radon hBase.
have hField := bounded_baire_field_locally_summable hm hr hBaire hM hb.
have hMul := @current_measurable_multiplier_representation R h2 (n + 1) m m
  setT hU R^o (fun a : R^o => `|a|) SN (@scalar_norm_separable R)
  (fun z (a : R^o) => a *: z)
  (@current_density_scalar_multiplication_bounded R h2 (n + 1) m) P hP g
  hField.
pose xi := fun x : UT => g x *: eta x.
have hRep : @is_current_integration_representation R h2 (n + 1) m setT hU
    P' mu xi.
  constructor.
  - exact: (distribution_representation_measure hMul).
  - exact: (distribution_representation_radon hMul).
  - exact: (distribution_representation_weak_measurable hMul).
  - exact: (distribution_representation_compact_norm hMul).
  move=> psi; have [psi' [-> hval]] := hAct psi.
  have hA := distribution_representation_action hBase psi'.
  rewrite (_ : (fun x : UT => ed (xi x) (dv psi x)) =
    (fun x => ed (eta x) (dv psi' x))); first exact: hA.
  apply: funext => x; rewrite /xi.
  have -> : dv psi' x = tval psi' (set_val x) by [].
  have -> : dv psi x = tval psi (set_val x) by [].
  by rewrite hval linearZ hom_scaleE linearZ.
have hS : rep P' by exists mu, xi.
exists hS.
have hFld : @is_locally_integrable_open_current_density R h2 (n + 1) m setT
    mu xi.
  exact: conj (distribution_representation_weak_measurable hRep)
    (distribution_representation_compact_norm hRep).
have hVar := @current_represented_original_variation R h2 (n + 1) m setT hU
  mu hm hr xi hFld P' hRep hS.
have hDensity : is_measure_density mu
    (real_total_integrand (fun x => VN (xi x))) (var P' hS).
  by rewrite hVar; exact: measure_with_density_laws.
apply: (measure_density_almost_equal hm hDensity).
apply: (measure_almost_everywhere_mono hm _
  (normalised_distribution_density_unit_norm hOriginal)) => x hx.
have hMass : VN (xi x) = `|g x|.
  by rewrite /xi (real_seminorm_scale hVN.1) hx mulr1.
exists (`|g x|)%:E; split; rewrite real_total_integrand_graph => //.
by rewrite hMass.
Qed.

(** Source for [normal_top_scalar_contraction_variation]: for P
    representable by integration and beta in D^0(R^{n+1}), P restricted
    beta is representable and ||P restricted beta|| = ||P|| restricted
    |beta|, Federer 4.1.7, pp. 356-358, as used for ||<S,p,y> restricted
    beta|| in 4.5.8, p. 481.  Supporting lemma (supplied proof
    detail). *)
Lemma normal_top_scalar_contraction_variation (P : C) (hP : rep P)
    (beta : @current_test_space R h2 (n + 1) setT hU 0) :
  exists hB : rep (@current_contraction R h2 (n + 1) 0 m setT hU
      (smooth_test_inclusion (@current_smooth_space_laws R h2 (n + 1) setT
        hU 0) beta) P),
    is_measure_density (var P hP) (real_total_integrand (fun x =>
      `|zero_form_value (@current_test_value R h2 (n + 1) setT hU 0 beta
        (set_val x))|)) (var _ hB).
Proof.
pose g := fun x : UT => zero_form_value
  (@current_test_value R h2 (n + 1) setT hU 0 beta (set_val x)).
have hc := @current_scalar_test_compact_continuous R h2 (n + 1) setT hU beta.
have [M [hM hb]] := compact_support_uniform_bound hc.
apply: (@normal_top_multiplier_variation P _ hP g M _ hM hb).
  apply: continuous_baire_function => x.
  apply: (@continuous_comp _ _ _ (g : UT -> real_line_metric R)
    (fun t : real_line_metric R => (t : real_norm_metric_space SN))).
    exact: hc.1.
  exact: real_scalar_norm_identity_continuous.
move=> psi; exists (@current_test_form_product R h2 (n + 1) 0 m setT hU
  (smooth_test_inclusion (@current_smooth_space_laws R h2 (n + 1) setT hU 0)
    beta) psi); split.
  exact: current_contraction_evaluation.
move=> x; exact: map_slice_scalar_product_values.
Qed.

End NormalTopScalarVariation.
