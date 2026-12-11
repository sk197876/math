(** Federer (1969), 4.5.6, pp. 478–479. Translation of a current
    carries its variation with bound one, by the exterior weight of
    the identity differential in 4.1.7. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom TensorUP GrassmannAbbreviations
  EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness
  ExteriorGrading ExteriorMaps ExteriorMapScaling CurrentSpaces CurrentDomain
  CurrentMapDifferential
  CurrentCoefficientNorms
  CurrentImageDensityPairing CurrentIntegrationCriterion CurrentTranslations
  CurrentDilation CurrentPushforwardWeight CurrentPushforwardVariation
  NormalisedCurrentSealed DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP CurrentAmbientVariation
  EuclideanAdditiveGroup MeasureUP MeasureBasic MeasurePushforward
  MeasureDensityUP MeasureDensity MeasureDensityTransfer MeasureScaleIntegral
  MeasureAlmostUP MeasureAlmostBasic RegularMeasureUP BorelRegularMeasureUP
  RadonBorelRegularity SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenTranslatedVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation F := (@setT X).
Local Notation hF := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation FT := (current_domain R n F).
Local Notation C := (@current_space R h2 n F hF j).
Local Notation rep := (@is_integration_representable_current R h2 n j F hF).
Local Notation var Q hQ := (@NormalisedCurrent.measure R h2 n j F hF Q hQ).
Local Notation ambient Q hQ := (@current_ambient_variation R h2 n j Q hQ).
Variable (z : X) (T : C).
Hypothesis hT : rep T.
Local Notation tau := (@euclidean_translation R n z).
Local Notation hImage := (fun (_ : X) (_ : True) => Logic.I).
Local Notation S := (@current_translation_pushforward R h2 n j z T).
Local Notation xi := (@NormalisedCurrent.auxiliary_density R h2 n j F hF T hT).

(** Source for [gauss_green_translated_representable]: the
    translation of a boundary representable by integration remains
    representable by 4.1.7, as used in 4.5.6, p. 479. *)
Lemma gauss_green_translated_representable : rep S.
Proof.
exact: (@current_pushforward_representable R h2 n n j F F hF hF T hT).
Qed.

(** Source for [gauss_green_translation_weight]: the translation
    factor is one almost everywhere, by 4.1.7 and 2.7.16. *)
Local Lemma gauss_green_translation_weight :
  measure_with_density (var T hT)
    (real_total_integrand (fun x => @current_vector_mass R h2 n j
      (@current_image_density R n n j F tau xi x))) = var T hT.
Proof.
have hN := @NormalisedCurrent.laws R h2 n j F hF T hT.
have hRep := normalised_distribution_representation_laws hN.
have hm := distribution_representation_measure hRep.
have hr := distribution_representation_radon hRep.
have hReg := borel_regular_is_regular hm (radon_borel_regular hm hr).
have eOne := @current_dilation_constant_density R FT (var T hT) hm 1 hReg ltr01.
have eScale : measure_scale 1 (var T hT) = var T hT.
  by apply: funext=> B; rewrite /measure_scale mul1e.
rewrite eScale in eOne; apply: (eq_trans _ eOne).
apply: funext=> B.
have hLaws := @measure_density_almost_equal R FT (var T hT)
  (measure_with_density (var T hT) (real_total_integrand
    (fun x => @current_vector_mass R h2 n j
      (@current_image_density R n n j F tau xi x)))) hm _ (real_total_integrand
      (fun _ => 1)) (measure_with_density_laws _ _).
rewrite hLaws; first by rewrite (measure_with_density_laws _ _ B).
apply: (@measure_almost_everywhere_mono R FT _ hm _ _ _
  (normalised_distribution_density_unit_norm hN))=> x hx.
exists (1 : R)%:E; split; apply/real_total_integrand_graph; last by [].
have eD : @current_map_differential R n n F tau (set_val x) =
    hom_of_linear (@linear_id R X).
  apply: current_map_differential_unique.
  exact: (@current_translation_differential R n z (set_val x)).
have eId : hom_as_linear (hom_of_linear (@linear_id R X)) =1 (@linear_id R X).
  by move=> y.
rewrite /current_image_density eD (@exterior_power_map_ext R X X _ (linear_id X)
  eId j (xi x))
  exterior_power_map_identity.
by rewrite hx.
Qed.

(** Source for [gauss_green_translated_variation_bound]: variation
    on an actual ambient set is bounded by the source variation on
    its preimage, as used in Federer 4.5.6, p. 479. *)
Lemma gauss_green_translated_variation_bound (hS : rep S) (B : set XT) :
  (ambient S hS B <= ambient T hT (tau @^-1` B))%E.
Proof.
have h := @current_pushforward_weighted_variation_bound R h2 n n j F F hF hF
  T hT tau hImage (@current_translation_smooth R n z)
  (@current_translation_proper R h2 n j z T) hS
  ((set_val : FT -> XT) @^-1` B).
rewrite /current_pushforward_weight gauss_green_translation_weight in h.
exact: h.
Qed.
End GaussGreenTranslatedVariation.
