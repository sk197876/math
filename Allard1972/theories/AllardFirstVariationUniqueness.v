(** Allard (1972), 4.3, printed p. 435, for M = U = R^n; blueprint al:4.3.
    The field η(V; ·) of 4.3(2) is ‖δV‖ almost unique: two ‖δV‖ measurable
    fields with values in the closed unit ball which represent δV by
    integration agree at ‖δV‖ almost all points ([allard_4_3_2_unique]).
    The proof follows the uniqueness of the representing density in Federer
    4.1.7, p. 358: by Federer 4.1.5, p. 350, test fields are dense in the
    L1 space of ‖δV‖, so both fields represent the same functional on all
    compactly supported continuous fields; the scalar uniqueness of Federer
    2.5.9, p. 100, and 2.5.14, p. 108, applies to each coordinate, and the
    local qualification of 2.5.14 disappears because R^n is a countable
    union of compact sets. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality functions reals constructive_ereal ereal topology
  normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric FiniteCoordinates Hom NormMetric HilbertFormCompactness
  MeasureUP CompactSupportFunctionUP Distributions SmoothTestSpaces
  DistributionVariationDomain FunctionLatticeUP ContinuousDualUP
  ContinuousDualSealed WeakEvaluationTopologySealed EuclideanOwnNormSeparable
  EuclideanOwnNormCompleteness NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP DistributionIntegralFieldUP
  RadonMeasureUP RealMetricBackground ContinuousPolarity DifferentialGradientUP
  MeasurePushforward PushforwardIntegral MeasurableGraphEquivalence
  MeasureIntegralGraphEquivalence MeasureIntegralUP MeasurableFunctionUP
  MeasureAlmostUP PartialFunctionUP SummableRealFunctionUP Annihilator
  FiniteDualDimension AbstractDualWeakEncoding WeakDualRealisationUP
  WeakDualRealisationSealed WeakDualRealisationMeasurable
  MeasurableBoundedDualFamily VectorDaniellRationalSpan
  VectorDaniellDualExtension VectorDaniellHypotheses
  RealTotalMeasurabilityProjection PushforwardMeasurabilityTransfer
  BoundedDualTestDensity OpenFamilyTopologyMathcomp CountablyFiniteLocalNull
  SmoothDomainCompactOpenCover RadonCompactCoverCountablyMeasurable
  MeasureAlmostBasic LocallyNullMeasureUP LocallyAlmostMeasureLaws
  WeakEvaluationMeasurableCoordinates RadonLatticeLocalUniqueness
  RealLatticeDensityUP RadonCompactScalarIntegral CompactContinuousVectorFields
  CompactContinuousVectorModule CompactContinuousVectorMeasurable
  TotalScalarMeasurability AbstractDualPartialPairing DualLoneIntegralSealed
  PartialFunctionBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariation
  AllardFirstVariationFunctional AllardFirstVariationRepresentation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Uniqueness.
Variable R : realType.
Variables n k : nat.
Local Notation Rn := (R_n R n).
Local Notation hBn := (@euclidean_inner_productP R n).
Local Notation hbn := (@coordinate_basisP R n).
Local Notation NX := (inner_norm hBn).
Local Notation hNX := (inner_norm_real_norm hBn).
Local Notation RM := (real_norm_metric_space hNX).
Local Notation RnM := (inner_metric_space hBn).
Local Notation GB := (grassmann_bundle R n k).
Local Notation TU := (setT : set Rn).
Local Notation hU := (@test_domain_interior R n).
Local Notation E := (distribution_smooth_space hNX hNX hU).
Local Notation ev := (@distribution_smooth_value R Rn Rn NX NX hNX hNX TU hU).
Local Notation hE := (distribution_smooth_laws hNX hNX hU).
Local Notation DT := (smooth_test_space hE).
Local Notation tv := (smooth_test_value hE).
Local Notation UT := (set_type (TU : set RM)).
Local Notation values := (smooth_test_values_hom hE).
Local Notation dvalues := (@distribution_domain_values R RM TU Rn DT values).
Local Notation YD := (@ContinuousDual.space R Rn NX hNX).
Local Notation ed := (@ContinuousDual.evaluation R Rn NX hNX).
Local Notation DN := (@ContinuousDual.norm R Rn NX hNX).
Local Notation hD := (@ContinuousDual.laws R Rn NX hNX).
Local Notation OD := (@WeakEvaluationTopology.opens R Rn YD
  (fun a y => ed a y)).
Local Notation hO := (@WeakEvaluationTopology.laws R Rn YD
  (fun a y => ed a y)).
Local Notation Bn := (@euclidean_inner_product R n).
Local Notation pol := (continuous_polarity hD).
Local Notation jv := (fun x : UT => (set_val x : RnM)).

(** Source for [polarity_gradient_space]: Federer 3.1.1, p. 209: R^n is
    finite dimensional, so the polarity is an isomorphism onto the dual.
    Supporting lemma. *)
Lemma polarity_gradient_space : differential_gradient_space hBn.
Proof. by left; exists n, (@coordinate_basis R n); exact: hbn. Qed.

(** Source for [polarity_dual_vector]: Federer 1.7.1, p. 27: the
    polarity of the representing vector of d is d. Supporting lemma. *)
Lemma polarity_dual_vector (d : YD) : pol (dual_vector d) = d.
Proof.
apply: (continuous_dual_injective hD); apply: hom_ext=> v.
by rewrite continuous_polarity_pairing (dual_vectorP d).1.
Qed.

(** Source for [dual_vector_polarity]: the representing vector of the
    polarity of u is u. Supporting lemma. *)
Lemma dual_vector_polarity (u : Rn) : dual_vector (pol u) = u.
Proof.
have [hinj _] := continuous_polarity_isomorphism hD polarity_gradient_space.
by apply: hinj; rewrite polarity_dual_vector.
Qed.

(** Source for [polar_field]: the dual valued field [x ↦ (v ↦ v • η(x))]
    on the subtype carrying the measure of Federer 4.1.5. Definition. *)
Definition polar_field (eta : Rn -> Rn) (x : UT) : YD := pol (eta (set_val x)).

(** Source for [polar_fieldE]: the evaluation of the dual valued field.
    Supporting lemma. *)
Lemma polar_fieldE (eta : Rn -> Rn) (x : UT) (v : Rn) :
  ed (polar_field eta x) v = Bn v (eta (set_val x)).
Proof. exact: continuous_polarity_pairing. Qed.

(** Source for [polar_field_norm]: Federer 3.1.1, p. 209: the dual norm
    of the polarity of u is |u|. Supporting lemma. *)
Lemma polar_field_norm (eta : Rn -> Rn) (x : UT) :
  DN (polar_field eta x) = NX (eta (set_val x)).
Proof.
have [_ [_ hnorm]] :=
  continuous_polarity_isomorphism hD polarity_gradient_space.
exact: hnorm.
Qed.

(** Source for [polar_field_measurable]: Federer 2.5.12, p. 105, and
    4.1.5, p. 349: a field with values in the closed unit ball whose
    scalar components are measurable is weakly measurable as a dual valued
    field. Supporting lemma. *)
Lemma polar_field_measurable (rho : set UT -> \bar R) (hm : is_measure rho)
    (eta : Rn -> Rn) :
  (forall x, NX (eta x) <= 1) ->
  (forall v, is_measure_measurable_function rho
    (real_total_integrand (fun x : UT => Bn v (eta (set_val x))))) ->
  is_measure_measurable_function rho (partial_function_total
    (fun x => (polar_field eta x : open_family_topological_space hO.1))).
Proof.
move=> hb hc.
have [Dq hDq] := @rational_dense_subspace_exists R Rn NX hNX
  (@euclidean_own_norm_separable R n).
pose kw x := abstract_dual_weak_point hD (polar_field eta x).
have hk x : dual_unit_ball hNX (val (kw x)).
  split; first exact: (@abstract_dual_functional_laws R Rn NX hNX YD
    ed DN hD _).
  by rewrite abstract_dual_weak_point_norm polar_field_norm.
have hcw y : Dq y -> is_measure_measurable_function rho
    (partial_function_total (fun x => (val (kw x) y : real_line_metric R))).
  move=> _.
  have e : (fun x => val (kw x) y) = (fun x : UT => Bn y (eta (set_val x))).
    by apply: funext=> x;
      rewrite abstract_dual_weak_point_evaluation polar_fieldE.
  rewrite e; exact: (@real_total_measurability_projection R UT rho hm
    (fun x : UT => Bn y (eta (set_val x))) (hc y)).
have hw := @bounded_dual_family_weak_measurable R UT Rn NX hNX rho hm Dq hDq kw
  hk hcw.
have hJ := WeakDualRealisation.laws hD.
have h := weak_dual_realisation_measurable hJ hO hm hw.
have e : (fun x => WeakDualRealisation.value hD (kw x)) = polar_field eta.
  apply: funext=> x; apply: (continuous_dual_injective hD); apply: hom_ext=> y.
  by rewrite (weak_dual_realisation_evaluation hJ)
    abstract_dual_weak_point_evaluation.
by rewrite e in h.
Qed.

Section Comparison.
Variable V : set GB -> \bar R.
Hypothesis hV : is_varifold V.
Variable rho : set UT -> \bar R.
Variable kk : UT -> YD.
Hypothesis hrep : is_normalised_distribution_representation hD hO dvalues
  (first_variation_distribution hV) rho kk.

Let hbase := normalised_distribution_representation_laws hrep.
Let hm : is_measure rho := distribution_representation_measure hbase.
Let hr : is_radon_measure rho := distribution_representation_radon hbase.
Local Notation SV := (first_variation_distribution hV).

Variable eta : Rn -> Rn.
Hypothesis heta_bound : forall x, NX (eta x) <= 1.
Hypothesis heta_measurable : forall v : Rn,
  is_measure_measurable_function (total_first_variation V)
    (real_total_integrand (fun x : RnM => Bn v (eta x))).
Hypothesis heta_integral :
  forall g Dg, is_first_variation_test_field setT g Dg ->
  is_measure_integral (total_first_variation V)
    (real_total_integrand (fun x : RnM => Bn (g x) (eta x)))
    (first_variation V Dg)%:E.

(** Source for [competitor_component_measurable]: the scalar components
    of η composed with the inclusion of the subtype are ρ measurable,
    because ‖δV‖ is the image of ρ under an injective map. Supporting
    lemma. *)
Lemma competitor_component_measurable (v : Rn) :
  is_measure_measurable_function rho
    (real_total_integrand (fun x : UT => Bn v (eta (set_val x)))).
Proof.
have h := heta_measurable v.
rewrite (representation_pushforward hrep) in h.
have hp := measurable_function_pushforward_precompose (u := jv) val_inj h.
apply: (measurable_function_graph_equivalent _ hp)=> x y.
change (partial_function_graph (real_total_integrand
    (fun x : RnM => Bn v (eta x))) (jv x) y <->
  partial_function_graph (real_total_integrand
    (fun x : UT => Bn v (eta (set_val x)))) x y).
by rewrite !real_total_integrand_graph.
Qed.

(** Source for [competitor_action]: Allard 4.3(2), p. 435, transported to
    the subtype: the dual valued field of η represents δV in the sense of
    Federer 4.1.5, p. 349. Supporting lemma. *)
Lemma competitor_action :
  is_distribution_integral_action rho ed (polar_field eta) dvalues SV.
Proof.
move=> psi.
have h := heta_integral (test_space_field psi).
rewrite -(first_variation_distributionE hV psi)
  (representation_pushforward hrep) in h.
have hmeas := measurable_function_pushforward_precompose (u := jv) val_inj h.1.
have hint := (measure_pushforward_integral_iff hm hmeas _).2 h.
apply: (measure_integral_graph_equivalent _ hint)=> x y.
change (partial_function_graph (real_total_integrand
    (fun y : RnM => Bn (tv psi y) (eta y))) (jv x) y <->
  partial_function_graph (real_total_integrand
    (fun x : UT => ed (polar_field eta x) (dvalues psi x))) x y).
by rewrite !real_total_integrand_graph polar_fieldE.
Qed.

(** Source for [competitor_density_locally_unique]: Federer 4.1.7,
    p. 358, with 2.5.9, p. 100, 2.5.14, p. 108, and 4.1.5, p. 350: the
    density k of Federer's representation and the dual valued field of η
    agree ρ locally almost everywhere. Supporting lemma. *)
Lemma competitor_density_locally_unique :
  measure_locally_almost_everywhere rho [set x | kk x = polar_field eta x].
Proof.
have hA := distribution_representation_weak_measurable hbase.
have hAUnit := normalised_distribution_density_unit_bound hrep.
have hAAction := distribution_representation_action hbase.
have hB := polar_field_measurable hm heta_bound competitor_component_measurable.
have hBUnit x : DN (polar_field eta x) <= 1 by rewrite polar_field_norm.
have hY := @euclidean_own_norm_complete R n.
have hSep := @euclidean_own_norm_separable R n.
pose I := @DualLoneIntegral.value R UT Rn NX hNX hSep YD ed DN hD OD hO rho hm
  kk hA hAUnit.
pose J := @DualLoneIntegral.value R UT Rn NX hNX hSep YD ed DN hD OD hO rho hm
  (polar_field eta) hB hBUnit.
have hI := @DualLoneIntegral.laws R UT Rn NX hNX hSep YD ed DN hD OD hO rho hm
  kk hA hAUnit.
have hJ := @DualLoneIntegral.laws R UT Rn NX hNX hSep YD ed DN hD OD hO rho hm
  (polar_field eta) hB hBUnit.
have hEqual := @bounded_dual_test_lone_integrals_equal R n Rn NX hNX
  hY hSep TU hU
  E ev hE YD ed DN hD OD hO rho hm hr kk (polar_field eta) hA hB
    hAUnit hBUnit SV
  hAAction competitor_action.
have hModule := @compact_continuous_vector_lattice_module R UT Rn NX hNX.
pose F := @radon_positive_compact_integral R UT rho hm hr.
have hF := @radon_positive_compact_integral_laws R UT rho hm hr.
pose Kplus := positive_function_lattice
  (@compactly_supported_continuous_functions R UT).
have hCoordinate y : measure_locally_almost_everywhere rho
    [set x | ed (kk x) y = ed (polar_field eta x) y].
  pose A f := I (partial_function_total (fun x : UT =>
    (f x *: y : real_norm_metric_space hNX))).
  have hLeft : is_real_lattice_density rho Kplus A (fun x => ed (kk x) y).
    split.
    - apply: (@real_total_scalar_measurable R UT rho hm).
      exact: (@weak_evaluation_measurable_coordinates R UT Rn YD
        (fun z y => ed z y) OD hO rho hm kk hA y).
    - move=> f hf.
      have hW := @vector_lattice_module_product R UT Rn NX hNX
        (@compactly_supported_continuous_functions R UT)
        (@compact_continuous_vector_fields R UT Rn NX hNX) hModule f y hf.1.
      have hLone := @compact_continuous_vector_lone_member R UT Rn NX
        hNX hSep rho
        hm hr F hF (fun x => f x *: y) hW.
      have hIntegral := measure_integral_graph_equivalent
        (@abstract_dual_partial_pairing_total_graph R UT Rn YD ed kk
          (fun x => f x *: y)) (@hI _ hLone).
      have hPoint : (fun x => ed (kk x) (f x *: y)) =
        (fun x => f x * ed (kk x) y).
        by apply: funext=> x; exact: linearZ.
      by rewrite hPoint in hIntegral.
  have hRight : is_real_lattice_density rho Kplus A
      (fun x => ed (polar_field eta x) y).
    split.
    - apply: (@real_total_scalar_measurable R UT rho hm).
      exact: (@weak_evaluation_measurable_coordinates R UT Rn YD
        (fun z y => ed z y) OD hO rho hm (polar_field eta) hB y).
    - move=> f hf.
      have hW := @vector_lattice_module_product R UT Rn NX hNX
        (@compactly_supported_continuous_functions R UT)
        (@compact_continuous_vector_fields R UT Rn NX hNX) hModule f y hf.1.
      have hLone := @compact_continuous_vector_lone_member R UT Rn NX
        hNX hSep rho
        hm hr F hF (fun x => f x *: y) hW.
      have hIntegral := measure_integral_graph_equivalent
        (@abstract_dual_partial_pairing_total_graph R UT Rn YD ed
          (polar_field eta) (fun x => f x *: y)) (@hJ _ hLone).
      have hPoint : (fun x => ed (polar_field eta x) (f x *: y)) =
          (fun x => f x * ed (polar_field eta x) y).
        by apply: funext=> x; exact: linearZ.
      rewrite hPoint -(hEqual _ hLone) in hIntegral; exact: hIntegral.
  exact: (@radon_compact_lattice_density_locally_unique R UT rho hm hr F A
    (fun x => ed (kk x) y) (fun x => ed (polar_field eta x) y) hF hLeft hRight).
have hAll := @measure_locally_almost_countable R UT
  [the choiceType of 'I_n] rho hm
  setT (fun i => [set x | ed (kk x) (@coordinate_basis R n i) =
    ed (polar_field eta x) (@coordinate_basis R n i)]) (countableP _)
  (fun i _ => hCoordinate (@coordinate_basis R n i)).
apply: (@measure_locally_almost_mono R UT rho hm _ _ _ hAll)=> x hx.
apply: (continuous_dual_injective hD); apply: hom_ext=> y.
rewrite (@basis_vector_expansion R Rn n (@coordinate_basis R n) hbn y)
  !linear_sum.
apply: eq_bigr=> i _; rewrite !linearZ.
exact: (congr1 (fun t : R^o => (dual_basis hbn i y : R) *: t) (hx i Logic.I)).
Qed.

(** Source for [competitor_density_unique]: the local qualification of
    Federer 2.5.14, p. 108, is void, because the subtype is a countable
    union of compact sets of finite ρ measure. Supporting lemma. *)
Lemma competitor_density_unique :
  measure_almost_everywhere rho [set x | kk x = polar_field eta x].
Proof.
have [C [W [hC [hW [hWC [hCover hWCover]]]]]] :=
  @smooth_domain_compact_open_cover R Rn NX hNX n
    (@coordinate_basis R n) hbn TU hU.
have hCount := @radon_compact_cover_countably_measurable R UT rho hm hr
  C hC hCover.
exact: (@countably_finite_locally_null_is_null R UT rho hm _ hCount
  competitor_density_locally_unique).
Qed.

(** Source for [representation_field_unique]: Allard 4.3, p. 435: η
    agrees with η(V; ·) at ‖δV‖ almost all points. Direct formalisation. *)
Theorem representation_field_unique :
  measure_almost_everywhere (total_first_variation V)
    [set y : RnM | eta y = representation_field kk y].
Proof.
have h := competitor_density_unique.
rewrite /measure_almost_everywhere (representation_pushforward hrep)
  /measure_pushforward.
suff -> : jv @^-1` (~` [set y : RnM | eta y = representation_field kk y]) =
    ~` [set x | kk x = polar_field eta x] by [].
apply/seteqP; split=> x /= hx he; apply: hx.
- by rewrite /representation_field test_domain_point_val he /polar_field
    dual_vector_polarity.
- rewrite /polar_field he /representation_field test_domain_point_val.
  by rewrite polarity_dual_vector.
Qed.

End Comparison.

(** Source for [allard_4_3_2_unique]: Allard 4.3, p. 435, for
    M = U = R^n: if ‖δV‖ is a Radon measure, two ‖δV‖ measurable fields
    with values in the closed unit ball which satisfy 4.3(2) agree at
    ‖δV‖ almost all points. Direct formalisation. *)
Theorem allard_4_3_2_unique (V : set GB -> \bar R) (eta1 eta2 : Rn -> Rn) :
  is_varifold V -> is_radon_measure (total_first_variation V) ->
  (forall x, NX (eta1 x) <= 1) ->
  (forall v : Rn, is_measure_measurable_function (total_first_variation V)
    (real_total_integrand (fun x : RnM => Bn v (eta1 x)))) ->
  (forall g Dg, is_first_variation_test_field setT g Dg ->
    is_measure_integral (total_first_variation V)
      (real_total_integrand (fun x : RnM => Bn (g x) (eta1 x)))
      (first_variation V Dg)%:E) ->
  (forall x, NX (eta2 x) <= 1) ->
  (forall v : Rn, is_measure_measurable_function (total_first_variation V)
    (real_total_integrand (fun x : RnM => Bn v (eta2 x)))) ->
  (forall g Dg, is_first_variation_test_field setT g Dg ->
    is_measure_integral (total_first_variation V)
      (real_total_integrand (fun x : RnM => Bn (g x) (eta2 x)))
      (first_variation V Dg)%:E) ->
  measure_almost_everywhere (total_first_variation V)
    [set x : RnM | eta1 x = eta2 x].
Proof.
move=> hV hr hb1 hm1 hi1 hb2 hm2 hi2.
have hfin (K : set RnM) (hK : compact K) := radon_compact_finite hr hK.
have [rho [kk hrep]] := first_variation_distribution_representation hV hfin.
have h1 := representation_field_unique hrep hb1 hm1 hi1.
have h2 := representation_field_unique hrep hb2 hm2 hi2.
have hmV := total_first_variation_is_measure hV.
apply: (measure_almost_everywhere_mono hmV _
  (measure_almost_everywhere_and hmV h1 h2)).
by move=> x [e1 e2]; rewrite /= e1 e2.
Qed.

End Uniqueness.
