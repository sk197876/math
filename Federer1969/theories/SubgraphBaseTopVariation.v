(** Federer (1969), 4.5.9, p. 487. If T = E^n restricted by f, its
    variation is Lebesgue measure weighted by |f|, including n = 0.
    Use the original density variation formula of 4.1.7, p. 358. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormMetricScaleContinuity
  NormDifferentialUP NormOpenDomainLaws NormClassZeroWhole InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingPairing Bilinear LipschitzUP
  MetricLocalLipschitzContinuity ScalarSignBorel RealMetricBackground
  CurrentDomain CurrentSpaces CurrentCoefficientNorms CurrentDensityUP
  CurrentDensityAction CurrentLebesgueDensity
  CurrentLebesgueDensityOpenRestriction CurrentOpenRestrictionIdentity
  CurrentIntegrationCriterion
  EuclideanTopCurrentMass CurrentDensityNormMeasurable
  DistributionIntegralFieldUP DistributionIntegrationRepresentationUP
  OpenCurrentDensityUP CurrentRepresentedDensityVariation
  NormalisedCurrentSealed MultivectorDualSealed CurrentAmbientVariation
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  EuclideanLebesgueDimensions EuclideanFullDomainMeasure
  EuclideanLebesgueCompactInner EuclideanRadonNormPresentation
  MeasureUP MeasureDensity MeasureDensityUP MeasurePushforward
  MeasureIntegralUP MeasureIntegralUniqueness RadonMeasureUP
  RadonBorelRegularity BorelRegularMeasureUP BorelMeasureAgreement
  CountablyFiniteDensityBorel RealTotalCharacteristicBounds
  DensityCharacteristicIntegral InjectiveSubsetIntegralTransport
  PushforwardMeasurabilityTransfer CovariantMeasureImage
  PartialFunctionPrecomposition PartialFunctionExtensionality
  SummableRealFunctionUP NormalTopCoefficient SubgraphCurrentStatement
  SubgraphCurrentDetermined.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphBaseTopVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation hFull := (fun (x : Z) (_ : True) =>
  norm_full_domain_interior NZ x).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation ST := (current_domain R n setT).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation DT := (@current_test_space R h2 n setT hV n).
Local Notation tv := (@current_test_value R h2 n setT hV n).
Local Notation rep := (@is_integration_representable_current R h2 n n setT hV).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation mu := (@euclidean_full_domain_measure R n).
Local Notation VN := (@current_vector_mass R h2 n n).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n n).
Local Notation top := (@normal_top_unit_vector R n).

Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R EZ
  (real_norm_metric_space hNA) setT f.
Local Notation xi := (fun x : Z => f x *: top).
Local Notation xiU := (fun x : ST => xi (set_val x)).
Local Notation D := (fun x : Z => `|f x|).
Local Notation DU := (fun x : ST => D (set_val x)).
Local Notation gamma := (measure_with_density Leb (real_total_integrand D)).
Local Notation muD := (measure_with_density mu (real_total_integrand DU)).

(** Source for [subgraph_base_top_density_integrable]: the graph case
    of the variation comparison on p. 487 of Federer 4.5.9 uses the
    continuous density f times the original top unit vector. Its local
    mass integrability follows from 4.1.7, p. 356. *)
Local Lemma subgraph_base_top_density_integrable :
  @is_locally_integrable_current_density R h2 n n Leb xi.
Proof.
have hf := metric_local_lipschitz_continuous_whole hLip.
have hC : continuous (fun x : EZ => (xi x : real_norm_metric_space hVN)).
  move=> x.
  have hfx := continuous_comp (hf x)
    (@scalar_norm_real_identity_continuous R (f x)).
  exact: (continuous_comp hfx
    (@real_norm_metric_scalar_orbit_continuous R (exterior_power Z n)
      VN hVN top (f x))).
apply: (@continuous_current_density_integrable R h2 n n xi).
exact: (@norm_continuous_whole_class_zero R Z (exterior_power Z n)
  NZ VN hNZ hVN xi hC).
Qed.

(** Source for [subgraph_base_top_density_mass]: the density in the
    first comparison of Federer 4.5.9, p. 487, has mass |f| since the
    ordered Euclidean top vector has mass one (4.1.7, p. 358). *)
Local Lemma subgraph_base_top_density_mass x : VN (xi x) = D x.
Proof.
by rewrite (real_seminorm_scale hVN.1) /normal_top_unit_vector
  euclidean_top_current_vector_mass_one mulr1.
Qed.

(** Source for [subgraph_top_density_representation]: T = E^n restricted
    by f is the original local Lebesgue density representation in
    Federer 4.5.9, p. 482 (4.1.7, pp. 356–358). Supporting lemma for
    identifying its variation in the first comparison on p. 487. *)
Lemma subgraph_top_density_representation (T : C) :
  @is_locally_integrable_current_density R h2 n n Leb xi ->
  @subgraph_current_restriction R h2 n T f ->
  @is_current_integration_representation R h2 n n setT hV T mu xiU.
Proof.
move=> hField hT.
have hFromAction (hI : forall x : Z, setT x ->
    norm_domain_interior NZ setT x)
    (P : @current_space R h2 n setT hI n) :
    (forall phi : @current_test_space R h2 n setT hI n,
      is_measure_integral Leb (real_total_integrand
        (fun x => pairing (xi x)
          (@current_test_value R h2 n setT hI n phi x)))
        (@current_value R h2 n setT hI n P phi)%:E) ->
    @is_current_integration_representation R h2 n n setT hI P mu xiU.
  have eI : hI = hFull by exact: Prop_irrelevance.
  move: P; rewrite eI => P hP.
  have hR := @current_lebesgue_density_open_action R h2 n n setT hFull xi
    hField P hP.
  by rewrite current_open_restriction_identity in hR.
apply: (hFromAction hV T) => psi.
have hAct := hT psi.
have e : (fun x : Z => @normal_top_coefficient R h2 n psi x * f x) =
    (fun x => pairing (xi x) (tv psi x)).
  apply: funext => x.
  by rewrite (linZ ((@pairing_bilinear R Z R^o n).1 _))
    subgraph_current_coefficient_pairing mulrC.
by rewrite e in hAct.
Qed.

(** Source for [subgraph_top_density_ambient_variation]: the variation
    of T = E^n restricted by f is Lebesgue measure weighted by |f|, as
    used in the first comparison in Federer 4.5.9, p. 487. Support via
    the 4.1.7 density formula and 2.4.18 under the whole-space inclusion. *)
Lemma subgraph_top_density_ambient_variation (T : C) :
  @is_locally_integrable_current_density R h2 n n Leb xi ->
  @subgraph_current_restriction R h2 n T f ->
  exists hT : rep T,
    @CurrentOpenAmbientVariation.value R h2 n n setT hV T hT = gamma.
Proof.
move=> hField hT.
have hR := subgraph_top_density_representation hField hT.
have hP : rep T by exists mu, xiU.
exists hP.
have hNuR : is_radon_measure
    (@CurrentOpenAmbientVariation.value R h2 n n setT hV T hP).
  rewrite current_open_ambient_variation_actual.
  clear hR hT.
  move: T hP.
  have eV : hV = hFull by exact: Prop_irrelevance.
  rewrite eV => P hP'.
  exact: (current_ambient_variation_laws hP').2.
pose nu := @CurrentOpenAmbientVariation.value R h2 n n setT hV T hP.
have hNu := @current_open_ambient_variation_measure R h2 n n setT hV T hP.
have hm := euclidean_lebesgue_is_measure R n.
have hPos := @real_total_nonnegative_almost R EZ Leb hm D
  (fun x => normr_ge0 (f x)).
have hGamma := measure_with_density_is_measure hm hPos.
have eMass : (fun x : Z => VN (xi x)) = D.
  by apply: funext => x; exact: subgraph_base_top_density_mass.
have hMeas := @current_density_mass_measurable R h2 n n EZ Leb hm xi
  (integrable_dual_field_weak_measurable hField).
rewrite eMass in hMeas.
have hLebR := euclidean_radon_norm_presentation hm
  (@euclidean_lebesgue_radon R n).
have hLebB := @radon_borel_regular R EZ Leb hm hLebR.
have hGammaR := @countably_finite_density_borel_regular R EZ Leb gamma _ hm
  hLebB (euclidean_lebesgue_countably_measurable R n)
  (measure_with_density_laws Leb _) hMeas hPos.
change (nu = gamma).
apply: (@borel_regular_measures_agree R EZ nu gamma hNu hGamma
  (@radon_borel_regular R EZ nu hNu hNuR) hGammaR) => B hBorel.
have hBare := @borel_regular_borel_measurable R EZ Leb hm hLebB B hBorel.
have hMu := distribution_representation_measure hR.
have hVal : injective (@set_val EZ setT) by move=> u v; exact: val_inj.
have hPre : measure_measurable mu (set_val @^-1` B).
  apply: (@measure_pushforward_preimage_measurable R ST EZ set_val mu B hVal).
  by rewrite euclidean_full_domain_measure_ambient.
have eMassU : (fun x : ST => VN (xiU x)) = DU.
  by apply: funext => x; exact: subgraph_base_top_density_mass.
have hMeasU := @current_density_mass_measurable R h2 n n ST mu hMu xiU
  (distribution_representation_weak_measurable hR).
rewrite eMassU in hMeasU.
have hPosU := @real_total_nonnegative_almost R ST mu hMu DU
  (fun x => normr_ge0 (f (set_val x))).
have hI := measurable_density_subset_integral hMu
  (measure_with_density_laws mu _) hPosU hMeasU hPre.
have hJ := measurable_density_subset_integral hm
  (measure_with_density_laws Leb _) hPos hMeas hBare.
have hTrans := @injective_image_subset_integral_iff R ST EZ mu Leb hMu
  set_val B (real_total_integrand D) (muD (set_val @^-1` B))
  hVal (@euclidean_full_domain_measure_ambient R n).
have e : partial_function_precompose (@set_val EZ setT)
    (real_total_integrand D) = real_total_integrand DU.
  apply: partial_function_graph_extensionality => x a.
  exact: precompose_total_integrand_graph.
rewrite e in hTrans.
have hF : @is_locally_integrable_open_current_density R h2 n n setT mu xiU.
  exact: (conj (distribution_representation_weak_measurable hR)
    (distribution_representation_compact_norm hR)).
have hVariation := @current_represented_original_variation R h2 n n
  setT hV mu hMu (distribution_representation_radon hR) xiU hF T hR hP.
rewrite eMassU in hVariation.
rewrite /nu current_open_ambient_variation_actual hVariation
  /measure_pushforward.
exact: (measure_integral_unique (hTrans.2 hI) hJ).
Qed.

(** Source for [subgraph_lipschitz_top_representation]: in the
    locally Lipschitz case of Federer 4.5.9, p. 487, the density of T
    satisfies the required local integrability by continuity. *)
Lemma subgraph_lipschitz_top_representation (T : C) :
  @subgraph_current_restriction R h2 n T f ->
  @is_current_integration_representation R h2 n n setT hV T mu xiU.
Proof.
exact: (subgraph_top_density_representation
  subgraph_base_top_density_integrable).
Qed.

(** Source for [subgraph_lipschitz_top_ambient_variation]: the variation
    of the base top current on p. 487 of Federer 4.5.9 is Lebesgue
    measure weighted by |f|, including when n = 0. *)
Lemma subgraph_lipschitz_top_ambient_variation (T : C) :
  @subgraph_current_restriction R h2 n T f ->
  exists hT : rep T,
    @CurrentOpenAmbientVariation.value R h2 n n setT hV T hT = gamma.
Proof.
exact: (subgraph_top_density_ambient_variation
  subgraph_base_top_density_integrable).
Qed.

End SubgraphBaseTopVariation.
