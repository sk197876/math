(** Axiom audit of the Allard subproject: Allard (1972), sections 2, 3, 4.2 and 4.3. The
    only axioms allowed are boolp.propositional_extensionality,
    boolp.functional_extensionality_dep and
    boolp.constructive_indefinite_description. *)
From Allard Require Import AllardHomInnerProduct AllardExteriorPowers AllardOrthogonalProjectors
  AllardGrassmann AllardGrassmannSubspaces AllardJacobians AllardProjectionFormula
  AllardProjectionContinuity.
From Allard Require Import AllardOrthogonalComplement AllardMeasures AllardSubmanifolds
  AllardBesicovitch AllardRadonMeasures.
From Allard Require Import AllardVarifolds AllardImageVarifold AllardRectifiableVarifolds
  AllardVarifoldScalings AllardFirstVariation AllardExteriorRankOne.
From Allard Require Import AllardSimpleProjection AllardTangentMeasurability AllardSetVarifold
  AllardRectifiableSum AllardRectifiableIntegral AllardRectifiableTangent AllardRectifiableDensity
  AllardRectifiableStructure AllardRectifiableSeries AllardProjectionSmooth
  AllardRectifiabilityPreliminaries AllardClassOneSectionExtension
  AllardRectifiabilityEquivalence AllardWeakTopology AllardWeakConvergence.
From Allard Require Import AllardCountableDense AllardMeasureDerivative AllardWeakMetric.
From Allard Require Import AllardBesicovitchMeasures.
From Allard Require Import AllardSubmanifoldCharts AllardSubmanifoldProjector.
From Allard Require Import AllardSubmanifoldFields AllardSecondFundamentalForm.
From Allard Require Import AllardSubmanifoldEquivalence.
From Allard Require Import AllardApproximateTangentCones AllardDensityIdentification
  AllardRectifiabilityCriterion.
From Allard Require Import AllardWeightDerivative AllardDisintegration
  AllardRectifiableDisintegration AllardIntegralDensity
  AllardVarifoldBlowup AllardVarifoldTangents
  AllardFirstVariationFunctional AllardFirstVariationRepresentation.
From Allard Require Import AllardFirstVariationUniqueness
  AllardFirstVariationDerivative AllardMeanCurvature.

(** Allard 2.2. *)
Print Assumptions allard_2_2_hom_inner.
Print Assumptions allard_2_2_hom_norm.
Print Assumptions allard_2_2_norm_comparison.
Print Assumptions rank_one_map_hom_inner.
Print Assumptions allard_2_2_1.
Print Assumptions allard_2_2_2.

(** Allard 2.3 and new:grass_compact. *)
Print Assumptions orthogonal_projector_frame.
Print Assumptions allard_2_3_1.
Print Assumptions allard_2_3_2.
Print Assumptions allard_2_3_3.
Print Assumptions allard_2_3_4.
Print Assumptions allard_2_3_5.
Print Assumptions orthogonal_projectors_compact.
Print Assumptions projection_grassmann_compact.
Print Assumptions projection_grassmann_separable.
Print Assumptions grassmann_bundle_locally_compact.
Print Assumptions grassmann_bundle_separable.
Print Assumptions allard_2_3_identification.

(** Allard 2.3, complementary projectors. *)
Print Assumptions orthogonal_projector_perp_is_orthogonal_projector.
Print Assumptions orthogonal_projector_perp_image.
Print Assumptions allard_2_3_perp.
Print Assumptions allard_2_3_perp_image.

(** Allard 2.5 and new:charts, the forward direction. *)
Print Assumptions allard_chart_homeomorphism.
Print Assumptions allard_chart_differential_inverse.
Print Assumptions allard_chart_tangent_range.
Print Assumptions allard_chart_tangent_inverse.
Print Assumptions allard_implies_federer_smooth.

(** new:charts, the projector formula and its smoothness. *)
Print Assumptions projection_formula_norm_class.
Print Assumptions projection_formula_norm_class_all_orders.
Print Assumptions smooth_euclidean_raw_differential.
Print Assumptions allard_chart_tangent_projector_smooth.

(** Allard 2.5 and new:charts with Federer's charts (3.1.19(4)). *)
Print Assumptions submanifold_chart_exists.
Print Assumptions submanifold_chart_open_domain.
Print Assumptions submanifold_chart_open_parameters.
Print Assumptions submanifold_chart_base_inverse.
Print Assumptions submanifold_chart_homeomorphism.
Print Assumptions submanifold_chart_tangent.
Print Assumptions submanifold_chart_differential_left_inverse.
Print Assumptions submanifold_smooth_map_coordinates.
Print Assumptions submanifold_chart_local_extension.
Print Assumptions submanifold_smooth_mapP.
Print Assumptions submanifold_chart_tangent_projector_smooth.

(** Allard 2.5(a), (c), (d): tangent projections, X(M), X^perp(M). *)
Print Assumptions submanifold_tangent_projector_unique.
Print Assumptions submanifold_tangent_projector_local.
Print Assumptions submanifold_tangent_part_exists.
Print Assumptions allard_2_5_c.

(** Allard 2.5(1)-(3): second fundamental form and mean curvature. *)
Print Assumptions derivative_field_symmetric.
Print Assumptions submanifold_normal_field_value.
Print Assumptions allard_2_5_1_a.
Print Assumptions allard_2_5_1_b.
Print Assumptions allard_2_5_1_c.

(** Allard 2.5 and new:charts, the converse and the equivalence. *)
Print Assumptions smooth_submanifold_local_graph.
Print Assumptions federer_implies_allard_smooth.
Print Assumptions allard_federer_smooth_equiv.

(** Allard 2.6(1), rem:2.6(1). *)
Print Assumptions allard_2_6_1_forward.
Print Assumptions allard_2_6_1_backward.
Print Assumptions allard_2_6_1.

(** Allard 2.6(2), Radon measures on locally compact separable metric spaces. *)
Print Assumptions is_allard_radon_measure.
Print Assumptions separable_locally_compact_compact_open_cover.
Print Assumptions allard_2_6_2_federer_to_allard.
Print Assumptions allard_2_6_2_allard_to_federer.
Print Assumptions allard_2_6_2.

(** Allard 2.6(2), the weak topology, rem:2.6(2) and 2.6(2)(a)–(d). *)
Print Assumptions radon_value_unique.
Print Assumptions radon_value_representation.
Print Assumptions allard_2_6_2_weak_topology.
Print Assumptions allard_radon_value_unique.
Print Assumptions allard_radon_value_representation.
Print Assumptions allard_radon_open_supremum.
Print Assumptions allard_2_6_2_a.
Print Assumptions allard_2_6_2_b.
Print Assumptions allard_weak_cvg_nonnegative.
Print Assumptions allard_2_6_2_c.
Print Assumptions allard_2_6_2_d.

(** Blueprint new:countable_dense. *)
Print Assumptions allard_tent_sum_approx.
Print Assumptions allard_tent_cutoff.
Print Assumptions new_countable_dense.

(** Allard 2.6(3) and rem:2.6(3). *)
Print Assumptions radon_value_measure_mono.
Print Assumptions allard_family_ae.
Print Assumptions allard_derivative_exists.
Print Assumptions allard_2_6_3.

(** Blueprint new:weak_metric. *)
Print Assumptions allard_weak_metric_triangle.
Print Assumptions new_countable_dense_enumeration.
Print Assumptions allard_weak_metric_value.
Print Assumptions allard_weak_metric_nbhs.
Print Assumptions allard_weak_metric_ball.
Print Assumptions allard_weak_metric_eq.
Print Assumptions new_weak_metric.

(** Allard 2.7(1), bounded family of centred closed balls. *)
Print Assumptions allard_2_7_1.

(** Allard 2.7(2) and rem:2.7(2). *)
Print Assumptions allard_2_7_2_estimate.
Print Assumptions allard_weak_limit_in_open.
Print Assumptions allard_support_complement_null.
Print Assumptions allard_2_7_2.

(** Allard 2.8(1)–(3). *)
Print Assumptions allard_hausdorff_measure_preimage.
Print Assumptions allard_2_8_1_borel_regular.
Print Assumptions allard_metric_ball_density_formula.
Print Assumptions allard_2_8_2_a.
Print Assumptions allard_2_8_2_b.
Print Assumptions allard_2_8_2_c.

(** Allard 2.8(4), new:rectifiable_equiv and 2.8(4)(a)(b). *)
Print Assumptions class_one_section_family.
Print Assumptions allard_section_image_countably_rectifiable.
Print Assumptions allard_rectifiable_measure_rectifiable.
Print Assumptions submanifold_allard_sections.
Print Assumptions measure_rectifiable_allard_rectifiable.
Print Assumptions new_rectifiable_equiv.
Print Assumptions allard_2_8_4_a.
Print Assumptions allard_2_8_4_b.

(** Allard rem:2.8(3), 2.8(5) and rem:2.8(5). *)
Print Assumptions allard_tangent_cone_outside.
Print Assumptions allard_restricted_density_transfer.
Print Assumptions allard_rem_2_8_3_tangent.
Print Assumptions allard_rem_2_8_3_compact.
Print Assumptions allard_rem_2_8_3_mono.
Print Assumptions allard_relative_derivate_metric_density_one.
Print Assumptions allard_carrier_metric_density_identification.
Print Assumptions allard_finite_absolute_continuous_density.
Print Assumptions allard_cone_zero_density.
Print Assumptions allard_stratum_rectifiable.
Print Assumptions allard_piece_density.
Print Assumptions allard_piece_agreement.
Print Assumptions allard_2_8_5_a.
Print Assumptions allard_2_8_5_b.
Print Assumptions allard_2_8_5_c.

(** Allard 2.4 and 2.4(1). *)
Print Assumptions allard_2_4.
Print Assumptions allard_2_4_gram.
Print Assumptions allard_2_4_1.

(** Allard 2.4: rank-one factorisation, norm comparisons and determinant. *)
Print Assumptions allard_2_4_rank_one_factor.
Print Assumptions allard_2_4_rank_at_most_one.
Print Assumptions allard_2_4_hilbert_norm.
Print Assumptions restricted_exterior_determinant.
Print Assumptions allard_2_4_determinant.
Print Assumptions allard_2_4_projector_rank_at_most_one.
Print Assumptions allard_2_4_projector_hilbert_norm.
Print Assumptions allard_2_4_projector_determinant.
Print Assumptions rank_one_map_norms_equal.
Print Assumptions rank_one_map_rank_at_most_one.

(** Blueprint new:projection_formula. *)
Print Assumptions projection_formula_operator_injective.
Print Assumptions projection_formula_map_symmetric.
Print Assumptions projection_formula_map_idempotent.
Print Assumptions projection_formula_map_image.
Print Assumptions projection_formula_jacobian.
Print Assumptions projection_formula_orthogonal_projector.
Print Assumptions projection_formula_domainE.
Print Assumptions projection_formula_domain_open.
Print Assumptions projection_formula_onP.
Print Assumptions projection_formula_continuous.
Print Assumptions projection_formula_grassmann_open.

(** Allard 3.1. *)
Print Assumptions allard_3_1.
Print Assumptions allard_3_1_weight_integral.
Print Assumptions allard_3_1_weight_borel_integral.

(** Allard 3.2(1). *)
Print Assumptions image_bundle_jacobian_continuous.
Print Assumptions image_bundle_map_continuous.
Print Assumptions image_bundle_map_proper.
Print Assumptions image_varifold_unique.
Print Assumptions image_varifoldP.
Print Assumptions allard_3_2_1_varifold.
Print Assumptions allard_3_2_1.
Print Assumptions allard_3_2_1_integral.
Print Assumptions allard_3_2_1_continuous_integral.
Print Assumptions allard_3_2_1_unique.
Print Assumptions image_bundle_map_plane.

(** Allard 3.2(2), homotheties and translations. *)
Print Assumptions allard_3_2_2.
Print Assumptions allard_3_2_2_translation.

(** Allard 3.3. *)
Print Assumptions allard_weight_positive_balls.
Print Assumptions allard_weight_derivative.
Print Assumptions allard_weight_derivative_limit.
Print Assumptions allard_weight_cut_integral.
Print Assumptions allard_ball_integral_exists.
Print Assumptions allard_quotient_limit.
Print Assumptions allard_disintegration_cvg.
Print Assumptions allard_disintegration_radon.
Print Assumptions allard_disintegration_unit_integral.
Print Assumptions allard_disintegration_integral.
Print Assumptions allard_3_3.

(** Allard 3.5(1)(a). *)
Print Assumptions allard_ball_mean_limit.
Print Assumptions allard_graph_pushforward_varifold.
Print Assumptions allard_disintegration_pushforward.
Print Assumptions allard_3_5_1_a_disintegration.
Print Assumptions allard_rectifiable_sum_weight.
Print Assumptions allard_3_5_1_a_if.
Print Assumptions allard_3_5_1_a.

(** Allard 3.5(1)(c). *)
Print Assumptions allard_natural_sum.
Print Assumptions allard_natural_prefix_sum.
Print Assumptions allard_3_5_1_c_only_if.
Print Assumptions allard_density_cell_bound.
Print Assumptions allard_density_sum_varifold.
Print Assumptions allard_3_5_1_c_if.
Print Assumptions allard_3_5_1_c.

(** Allard 3.4 and 3.4(1)–(3). *)
Print Assumptions varifold_blowup_integral.
Print Assumptions varifold_blowup_radon_value.
Print Assumptions varifold_blowup_weight.
Print Assumptions varifold_weight_weak_cvg.
Print Assumptions varifold_tangents_blowup.
Print Assumptions varifold_blowup_ball_bound.
Print Assumptions varifold_blowup_density_cvg.
Print Assumptions allard_3_4_1.
Print Assumptions allard_3_4_2.
Print Assumptions tangent_ball_cutoff_bound.
Print Assumptions varifold_blowup_ball_integral.
Print Assumptions allard_3_4_3_limit.
Print Assumptions allard_3_4_3.

(** Allard 4.2: the first variation and its total variation. *)
Print Assumptions first_variation_integrand_K.
Print Assumptions first_variation_integral.
Print Assumptions test_field_product.
Print Assumptions first_variation_add.
Print Assumptions first_variation_scale.
Print Assumptions first_variation_measure_scale.
Print Assumptions total_first_variation_open.
Print Assumptions first_variation_open_mass_cover.
Print Assumptions total_first_variation_is_measure.
Print Assumptions total_first_variation_borel_regular.
Print Assumptions total_first_variation_largest.
Print Assumptions first_variation_bound.
Print Assumptions stationary_first_variation_zero.
Print Assumptions stationary_total_first_variation.

(** Allard 4.3(2): representation of the first variation by integration. *)
Print Assumptions test_space_field.
Print Assumptions test_field_lift.
Print Assumptions first_variation_distribution_field.
Print Assumptions first_variation_distribution_finite.
Print Assumptions first_variation_distribution_representation.
Print Assumptions representation_measure_eq.
Print Assumptions representation_field_unit.
Print Assumptions representation_field_measurable.
Print Assumptions representation_integral.
Print Assumptions allard_4_3_2.

(** Allard 4.3: uniqueness of eta(V; .). *)
Print Assumptions polar_field_measurable.
Print Assumptions competitor_action.
Print Assumptions competitor_density_unique.
Print Assumptions representation_field_unique.
Print Assumptions allard_4_3_2_unique.

(** Allard 4.3(3): the derivative of the total variation. *)
Print Assumptions euclidean_radon_centered_vitali.
Print Assumptions radon_derivation_context.
Print Assumptions first_variation_weight_null_open.
Print Assumptions allard_4_3_3_finite.
Print Assumptions allard_4_3_3_singular_null.
Print Assumptions allard_4_3_3_measurable.
Print Assumptions allard_4_3_3_decomposition.

(** Allard 4.3(4)-(5): the generalised mean curvature. *)
Print Assumptions first_variation_borel_version.
Print Assumptions allard_4_3_4.
Print Assumptions allard_4_3_5.

(** Allard 3.5 (partial). *)
Print Assumptions approximate_tangent_plane_exists.
Print Assumptions approximate_tangent_cone_closed_ball_local.
Print Assumptions set_approximate_tangent_plane_ae.
Print Assumptions set_varifold_unique.
Print Assumptions set_varifold_weight_borel.

(** Blueprint new:simple_to_projection. *)
Print Assumptions simple_projection_hom_continuous.
Print Assumptions simple_projection_hom_projector.
Print Assumptions simple_projection_hom_image.

(** Allard 3.5 and blueprint al:3.5:lem. *)
Print Assumptions set_tangent_plane_measurable.
Print Assumptions set_tangent_borel_version.
Print Assumptions set_varifold_is_varifold.
Print Assumptions set_varifold_set_varifold.
Print Assumptions set_varifold_weight.
Print Assumptions set_varifold_integral.
Print Assumptions rectifiable_varifold_weight.
Print Assumptions rectifiable_varifold_representation.
Print Assumptions rectifiable_varifold_pushforward.
Print Assumptions rectifiable_varifold_integral.
Print Assumptions rectifiable_sum_tangent_equal.
Print Assumptions rectifiable_sum_tangent_agree.
Print Assumptions rectifiable_sum_tangent_plane_ae.
Print Assumptions rectifiable_sum_tangent_measurable.
Print Assumptions rectifiable_sum_density_ae.
Print Assumptions rectifiable_sum_density_positive_finite.
Print Assumptions rectifiable_sum_measure_with_density.
Print Assumptions rectifiable_sum_measure_metric_density.

(** Allard 3.5(1). *)
Print Assumptions allard_3_5_1_a_only_if.
Print Assumptions allard_3_5_1_b_tangent_ae.
Print Assumptions allard_3_5_1_b_measurable.
Print Assumptions allard_3_5_1_b_pushforward.
Print Assumptions allard_3_5_1_b_integral.
Print Assumptions allard_3_5_1_b_weight.
Print Assumptions allard_3_5_1_b.

(** Allard 3.5(2), and the integral varifolds of 3.5. *)
Print Assumptions rectifiable_indexed_sum_iterated.
Print Assumptions allard_3_5_2.
Print Assumptions integral_varifold_rectifiable.
Print Assumptions allard_3_5_2_integral.

(** Allard 4.2, Euclidean first variation and stationarity. *)
Print Assumptions allard_4_2_lem.
Print Assumptions first_variation_integrand_simplified.
Print Assumptions first_variation_value_simplified_iff.
Print Assumptions stationary_first_variation_simplified_iff.

(** Allard 2.5(1), the local finite-class version used by MK2 3.2. *)
From Allard Require Import FiniteSubmanifoldDerivative AllardFiniteSecondFundamentalForm.
Print Assumptions finite_euclidean_raw_differential.
Print Assumptions is_local_second_fundamental_form.
Print Assumptions allard_2_5_1_local_second_fundamental_form.

(** Allard 2.5(1), the local class-two normal field and uniqueness. *)
From Allard Require Import AllardFiniteSecondFundamentalFormUnique.
Print Assumptions allard_2_5_1_finite_normal_field_value.
Print Assumptions allard_2_5_1_finite_second_fundamental_form_unique.

(** Tangent projectors on finite-class submanifolds. *)
From Allard Require Import AllardFiniteTangentProjector.
Print Assumptions allard_is_finite_tangent_projector.
Print Assumptions allard_finite_tangent_projector_unique.
Print Assumptions allard_finite_tangent_projector_exists.
Print Assumptions allard_finite_tangent_projector_graph.
Print Assumptions allard_finite_tangent_projector.
Print Assumptions allard_finite_normal_projector.
Print Assumptions allard_finite_tangent_projector_specification.
Print Assumptions allard_finite_normal_projector_specification.
From Allard Require Import AllardFiniteTangentProjectorClass.
Print Assumptions allard_finite_tangent_projector_class_one.

(** Allard 8.9(2), the scalar product of two orthogonal projectors. *)
From Allard Require Import AllardProjectorProductTrace.
Print Assumptions allard_8_9_2.

(** Allard 2.5(2) and (3), the mean curvature of a class-two submanifold. *)
From Allard Require Import AllardFiniteMeanCurvature.
Print Assumptions allard_finite_tangent_projector_rank.
Print Assumptions allard_finite_mean_curvature_unique.
Print Assumptions allard_2_5_2_finite_mean_curvature.

(** Allard 8.9(3), the operator norm of the difference of two projectors. *)
From Allard Require Import AllardProjectionGapDecomposition AllardLeastSingularValue
  AllardProjectionCrossNorm AllardProjectionDifferenceNorm.
Print Assumptions allard_projection_gap_maximum.
Print Assumptions allard_adjoint_least_unit_comparison.
Print Assumptions allard_projection_cross_norm_le.
Print Assumptions allard_8_9_3.

(** Allard 4.11, lower semicontinuity of the first variation. *)
From Allard Require Import AllardFirstVariationLowerLimit.
Print Assumptions allard_4_11.

(** Allard 4.12(1), the dilation formula for the first variation. *)
From Allard Require Import AllardFirstVariationAffineAction AllardFirstVariationDilation.
Print Assumptions first_variation_pullback_admissible.
Print Assumptions first_variation_affine_action.
Print Assumptions allard_4_12_1.

From Allard Require Import AllardFirstVariationBlowup.
Print Assumptions varifold_blowup_first_variation_bound.
Print Assumptions allard_4_12_2.

(** Allard 5.1(1), the differential and projection pairing of a radial test. *)
From Allard Require Import AllardRadialTestDivergence.
Print Assumptions allard_radial_test_differential.
Print Assumptions allard_radial_test_differential_origin.
Print Assumptions allard_radial_test_divergence.

From Allard Require Import AllardRadialFirstVariation.
Print Assumptions allard_radial_tangent_normal_sum.
Print Assumptions allard_radial_first_variation_integrals.
Print Assumptions allard_radial_first_variation_integrals_with_polar_field.

From Allard Require Import AllardRadialNormalDensity AllardRadialCumulativeMeasures.
Print Assumptions allard_radial_normal_term_bounds.
Print Assumptions allard_radial_normal_density.
Print Assumptions allard_radial_cumulative_measures_radon.
Print Assumptions allard_radial_cumulative_measuresE.

From Allard Require Import AllardRadialVariationDensity AllardRadialVariationCumulative.
Print Assumptions allard_radial_variation_moment_parts.
Print Assumptions allard_radial_variation_moment_bound.
Print Assumptions allard_radial_variation_moment_measurable.
Print Assumptions allard_radial_variation_density_radon.
Print Assumptions allard_radial_variation_measures_radon.
Print Assumptions allard_radial_variation_cumulativeE.

From Allard Require Import AllardRadialStieltjesIdentity.
Print Assumptions allard_radial_stieltjes_identity.

From Allard Require Import AllardRadialStieltjesParts.
Print Assumptions allard_radial_stieltjes_parts.

From Allard Require Import AllardRadialSmoothTest.
Print Assumptions allard_radial_test_field_from_profile.
Print Assumptions allard_radial_constant_profile_identity.

From Allard Require Import AllardRadialScalarCutoff AllardRadialProfileFlattening
  AllardRadialFlattenedTests AllardRadialDerivativePrimitive AllardRadialDerivativeCumulative.
Print Assumptions allard_radial_scalar_cutoff_laws.
Print Assumptions allard_flattened_radial_profile_plateau.
Print Assumptions allard_radial_profile_flattening_errors.
Print Assumptions allard_radial_flattened_class.
Print Assumptions allard_radial_flattened_differential.
Print Assumptions allard_radial_actual_derivative_primitive.
Print Assumptions allard_radial_derivative_measures_radon.
Print Assumptions allard_radial_derivative_cumulative.

From Allard Require Import AllardRadialScalarRegularity AllardRadialCompactError AllardRadialNormalError.
Print Assumptions allard_radial_scalar_derivative_regular.
Print Assumptions allard_radial_compact_scalar_bounds.
Print Assumptions allard_radon_compact_value_bound.
Print Assumptions allard_radial_normal_value_error.

From Allard Require Import AllardRadialCompactParts AllardRadialCumulativeFiniteness
  AllardRadialCumulativeTest.
Print Assumptions allard_radial_compact_parts.
Print Assumptions allard_radius_image_negative_null.
Print Assumptions allard_radial_cumulative_finite.
Print Assumptions allard_radial_cumulative_test_integral.

From Allard Require Import AllardRadialCumulativeDensity AllardRadialVariationBound.
Print Assumptions allard_scalar_lebesgue_radon.
Print Assumptions allard_closed_ray_cumulative_monotone.
Print Assumptions allard_closed_ray_cumulative_nonnegative.
Print Assumptions allard_radial_cumulative_density_measurable.
Print Assumptions allard_radial_cumulative_density_radon.
Print Assumptions allard_radial_variation_cumulative_bound.

From Allard Require Import AllardRadialGeneralProfile AllardRadialDerivativeBalance
  AllardRadialScalarCoordinate AllardRadialScalarTransport.
Print Assumptions allard_radial_general_profile_identity.
Print Assumptions allard_radial_derivative_balance.
Print Assumptions allard_radial_scalar_coordinate.
Print Assumptions allard_radial_scalar_transport_radon.
Print Assumptions allard_radial_scalar_transport_value.

From Allard Require Import AllardFirstVariationLocality AllardLocalVarifolds
  AllardLocalFirstVariation.
Print Assumptions allard_first_variation_locality.
Print Assumptions allard_local_base_cut_varifold.
Print Assumptions allard_local_base_cut_density_agreement.
Print Assumptions allard_local_total_first_variation_is_measure.
Print Assumptions allard_local_total_first_variationE.

(** Allard 3.5(1)(b)–(c), natural multiplicity on the rectifiable carrier. *)
From Allard Require Import AllardIntegralCarrier.
Print Assumptions allard_integral_carrier.
Print Assumptions allard_integral_carrier_data.

From Allard Require Import AllardIntegralCarrierTangent.
Print Assumptions allard_integral_carrier_tangent.

(** Allard 6.4, passage of the bounds on the open cover to the limit. *)
From Allard Require Import AllardCompactnessOpenBounds.
Print Assumptions allard_compactness_open_bound.

From Allard Require Import AllardRadialTestProfiles.
Print Assumptions allard_radial_profile_of_test.
Print Assumptions allard_radial_test_of_profile.

From Allard Require Import AllardRadialIntegratingFactor.
Print Assumptions allard_radial_integrating_factor_power.
Print Assumptions allard_radial_integrating_factor_derivative.

From Allard Require Import AllardFirstVariationScalarProduct.
Print Assumptions allard_first_variation_scalar_product_integrand.

From Allard Require Import AllardRadialSignedDistribution AllardRadialWeightedValues.
Print Assumptions allard_radial_signed_distribution_zero.
Print Assumptions allard_radial_cumulative_density_negative_null.
Print Assumptions allard_radial_cumulative_density_value.
Print Assumptions allard_radial_radius_weight_laws.
Print Assumptions allard_radial_compact_endpoints.

From Allard Require Import AllardRadialDistributionBalance AllardRadialLogarithmicRate.
Print Assumptions allard_radial_distribution_balance.
Print Assumptions allard_radial_mass_positive_from_support.
Print Assumptions allard_radial_logarithmic_rate_bound.

From Allard Require Import AllardRadialCompactApproximation AllardRadialEndpointBalance.
Print Assumptions allard_radial_compact_smooth_approximation.
Print Assumptions allard_radial_extend_compact_signed_identity.
Print Assumptions allard_radial_logarithmic_cancellation.
Print Assumptions allard_radial_endpoint_balance.

From Allard Require Import AllardRadialTestLimit AllardRadialRateIntegrability AllardRadialAnnulusIntegral.
Print Assumptions allard_radial_eventual_test_limit.
Print Assumptions allard_radial_logarithmic_rate_measurable.
Print Assumptions allard_radial_logarithmic_rate_summable.
Print Assumptions allard_radial_normal_integral_transport.
Print Assumptions allard_radial_annulus_profile.

From Allard Require Import AllardRadialLogPrimitive AllardWeightedFirstVariation.
Print Assumptions allard_radial_log_primitive.
Print Assumptions allard_weighted_varifold.
Print Assumptions allard_weighted_first_variation.

From Allard Require Import AllardRadialIntervalCutoff AllardRadialFactorDerivative.
Print Assumptions allard_radial_interval_cutoff_laws.
Print Assumptions allard_radial_weighted_factor.
Print Assumptions allard_radial_weighted_factor_derivative.

From Allard Require Import AllardRadialFactorPrimitive AllardRadialCompactFactor AllardRadialIntervalParts.
Print Assumptions allard_radial_factor_prefix_integrals.
Print Assumptions allard_radial_compact_factor.
Print Assumptions allard_radial_signed_derivative_cumulative.
Print Assumptions allard_radial_interval_parts.
Print Assumptions allard_radial_distribution_balance_with_measures.

From Allard Require Import AllardRadialKappa AllardRadialHalfOpenBorel AllardRadialHalfOpenIdentity
  AllardRadialMeasureData AllardRadialBoundedDerivativeMeasures AllardRadialIntervalDerivative
  AllardRadialPrimitiveBound AllardWeightedVarifoldPlateau.
Print Assumptions allard_radial_kappa_bound.
Print Assumptions allard_radial_kappa_borel.
Print Assumptions allard_radial_kappa_integral.
Print Assumptions allard_radial_half_open_borel.
Print Assumptions allard_radial_half_open_signed_identity.
Print Assumptions allard_radial_measure_data.
Print Assumptions allard_radial_bounded_derivative_measures.
Print Assumptions allard_radial_interval_derivative_laws.
Print Assumptions allard_radial_log_primitive_lipschitz.
Print Assumptions allard_weighted_varifold_plateau.

From Allard Require Import AllardRadialSmoothLocalisation AllardCompactnessStatement
  AllardLocalIntegralCut.
Print Assumptions allard_radial_smooth_localisation.
Print Assumptions allard_6_4_sequential.
Print Assumptions allard_local_integral_cut.

From Allard Require Import AllardRadialIntervalBalance AllardRadialExponentialComparison
  AllardWeightedVariationFinite AllardLocalIntegralAgreement AllardRadialFactorLipschitz
  AllardRadialMonotoneLimit AllardRadialLocalVarifold AllardRadialStationaryMoment.
Print Assumptions allard_radial_distribution_interval_balance.
Print Assumptions allard_radial_constant_rate_bound.
Print Assumptions allard_radial_exponential_comparison.
Print Assumptions allard_weighted_variation_finite.
Print Assumptions allard_integral_on_support.
Print Assumptions allard_local_integral_agreement.
From Allard Require Import AllardRadialMonotonicity AllardRadialTranslation
  AllardMonotonicityIdentity AllardMonotonicityFormula AllardMonotonicityLemmaStatement
  AllardMonotonicityLemma.
Print Assumptions allard_radial_monotonicity_at_origin.
Print Assumptions allard_radial_stationary_identity_at_origin.
Print Assumptions allard_5_1_1_euclidean.
Print Assumptions allard_5_1_1.
Print Assumptions allard_5_1_monotone_step.
Print Assumptions allard_monotonicity_density.
Print Assumptions allard_new_mono.
Print Assumptions allard_5_1_2_monotonicity.
Print Assumptions allard_5_1_3.
From Allard Require Import AllardZeroSetTangency.
Print Assumptions allard_4_6_1.
From Allard Require Import AllardZeroSetTangencyOpen.
Print Assumptions allard_4_6_1_open.
From Allard Require Import AllardConeStatement.
Print Assumptions allard_5_4_statement.
From Allard Require Import AllardFirstVariationSupportAgreement.
Print Assumptions first_variation_scalar_multiple.
Print Assumptions first_variation_open_support_agreement.
From Allard Require Import AllardMonotonicityDensity AllardDensityExistence.
Print Assumptions allard_5_1_2_identity.
Print Assumptions allard_5_1_2.
Print Assumptions allard_5_1_2_upper_semicontinuous.
Print Assumptions allard_4_3_3_local.
Print Assumptions allard_5_1_4.

From Allard Require Import AllardSplittingLemma.
Print Assumptions allard_6_1_of_statements.

From Allard Require Import AllardDensitySum.
Print Assumptions allard_6_2_of_statements.

From Allard Require Import AllardSliceProfile AllardSuperlevelVariation
  AllardSuperlevelVariationOpen.
Print Assumptions allard_slice_profiles.
Print Assumptions allard_4_10_1.
Print Assumptions allard_4_10_1_open.
Print Assumptions slice_local_variation_measurable.

From Allard Require Import AllardLocalVarifoldSimilarity.
Print Assumptions allard_similarity_set_varifold.
Print Assumptions allard_blowup_similarity.
Print Assumptions allard_local_similarity_radon_value.
Print Assumptions allard_local_similarity_integral.
Print Assumptions allard_local_similarity_variation.

From Allard Require Import AllardLocalVarifoldOpenRestriction.
Print Assumptions allard_local_open_restrict_varifold.
Print Assumptions allard_local_open_restrict_integral.
Print Assumptions allard_local_open_restrict_variation.
Print Assumptions allard_local_open_restrict_density.
Print Assumptions allard_local_open_restrict_with_density.
Print Assumptions allard_local_open_restrict_weight_agree.

From Allard Require Import AllardSliceVariation.
Print Assumptions allard_4_10_2.

From Allard Require Import AllardSplittingFinal.
Print Assumptions allard_6_1.
Print Assumptions allard_6_2.

From Allard Require Import AllardLocalWeightRegularity.
Print Assumptions allard_local_weight_borel_measurable.
Print Assumptions allard_local_weight_borel_regular.
Print Assumptions allard_local_weight_derivation_measure.
Print Assumptions allard_integral_hausdorff_weight_bound.
From Allard Require Import AllardLocalIntegralDensity.
Print Assumptions allard_local_3_5_1_c.
Print Assumptions allard_local_density_at_least_one.
From Allard Require Import AllardLocalFirstVariationRepresentation.
Print Assumptions allard_4_3_2_local_unique.
Print Assumptions allard_4_3_2_open.
Print Assumptions allard_4_3_2_open_unique.
Print Assumptions allard_local_etaP.
From Allard Require Import AllardLocalRepresentationCorollaries.
Print Assumptions allard_5_1_1_field.
Print Assumptions allard_5_1_1_eta.
Print Assumptions allard_4_10_1_open_eta.
From Allard Require Import AllardLocalIntegralCarrierTangent.
Print Assumptions allard_local_integral_carrier_tangent.
From Allard Require Import AllardCompactnessBadBalls AllardCompactnessFibreCount.
Print Assumptions allard_6_3_bad_ball_bound.
Print Assumptions allard_6_3_fibre_count.
From Allard Require Import AllardRectifiableMapTangents.
Print Assumptions allard_2_8_6_image_measurable.
Print Assumptions allard_2_8_6_b_lipschitz.
From Allard Require Import AllardRectifiableMapArea AllardGraphProjectionBounds.
Print Assumptions allard_2_8_6_a_lipschitz.
Print Assumptions allard_8_9_5.
From Allard Require Import AllardRectifiableMapDifferentials AllardCompactProjectionImage.
Print Assumptions allard_2_8_6_a_tangent_jacobian.
Print Assumptions allard_2_8_6_b_differentiable.
Print Assumptions allard_compact_projection_image_radon.
Print Assumptions allard_compact_projection_image_weight.
From Allard Require Import AllardCompactProjectionWeak.
Print Assumptions allard_compact_projection_image_weak.
From Allard Require Import AllardCompactnessFibreGeometry.
Print Assumptions allard_6_3_good_projection_fibre.
From Allard Require Import AllardLocalWeakSelection AllardLocalWeightWeakBounds
  AllardLocalLimitStationary AllardWeakDensityRadius AllardWeakDensityCentres
  AllardWeakDensityRestriction AllardWeakDensityCompactDomain AllardWeakDensityLowerBound.
Print Assumptions allard_2_7_2_of_open_bounds.
Print Assumptions allard_local_varifold_weak_selection.
Print Assumptions allard_local_weight_weak_bounds.
Print Assumptions allard_local_limit_stationary.
Print Assumptions allard_5_4_density_from_close_points.
Print Assumptions allard_5_4_centres_from_support.
Print Assumptions allard_5_4_of_restricted_weak_limit.
Print Assumptions allard_5_4_of_density_strata_compact_domain.
Print Assumptions allard_5_4_joint_sequence.

From Allard Require Import AllardLinearTangentJacobian AllardLinearCarrierArea
  AllardLinearFibreMultiplicity AllardRectifiableSeriesIntegral AllardLinearImageMass.
Print Assumptions allard_linear_tangent_jacobian.
Print Assumptions allard_3_5_3_linear_carrier_area.
Print Assumptions allard_fibre_series_multiplicity.
Print Assumptions allard_rectifiable_series_integral.
Print Assumptions allard_3_5_3_linear_image_mass.

From Allard Require Import AllardCompactnessBadLocus AllardCompactnessGoodCentres
  AllardCompactnessParameters AllardCompactnessRestrictedLimit AllardCompactnessWeakTilt
  AllardCompactnessPlaneTilt AllardCompactnessProjectionMass AllardPlaneDiskVolume
  AllardCompactnessIntegerLimit.
Print Assumptions allard_6_3_bad_ball_locus_open.
Print Assumptions allard_6_3_good_centres.
Print Assumptions allard_6_3_enlargement_parameters.
Print Assumptions allard_6_3_good_restrictions_weak.
Print Assumptions allard_6_3_weighted_weak.
Print Assumptions allard_6_3_weighted_compact_vanish.
Print Assumptions allard_6_3_local_tilt_measure_laws.
Print Assumptions allard_6_3_local_tilt_compact_cut.
Print Assumptions allard_6_3_image_mass_bound.
Print Assumptions allard_plane_disk_volume.
Print Assumptions allard_plane_disk_boundary_null.
Print Assumptions allard_plane_projection_jacobian_one.
Print Assumptions allard_6_3_projected_mass_integer.

From Allard Require Import AllardStationaryBallEquality AllardStationaryRadialTangency.
Print Assumptions allard_stationary_normalised_mass_bound.
Print Assumptions allard_5_2_2_radial_mass_constant.
Print Assumptions allard_5_1_2_tangency_of_equal_ball.
Print Assumptions allard_5_2_2_radial_tangency.

From Allard Require Import AllardOpenRestrictionWeak AllardPlaneCarrier
  AllardCompactnessLocalImageMass AllardCompactnessPlaneLimit
  AllardCompactnessWeakData AllardCompactnessLocalTiltDecay
  AllardCompactnessSelectSequence AllardCompactnessFibreLimit AllardCompactnessLocalInteger
  AllardCompactnessIntegerNeighbourhood AllardWholeSpaceVarifold AllardCompactnessInteger.
Print Assumptions allard_open_restriction_weak.
Print Assumptions allard_plane_varifold_graph.
Print Assumptions allard_6_3_local_image_mass_bound.
Print Assumptions allard_6_3_plane_weak_bounds.
Print Assumptions allard_6_3_local_tilt_decay.
Print Assumptions allard_6_3_select_good_sequence.
Print Assumptions allard_6_3_from_good_centres.
Print Assumptions allard_6_3_local.
Print Assumptions allard_6_3_neighbourhood.
Print Assumptions allard_whole_space_variation_open.
Print Assumptions allard_6_3.

From Allard Require Import AllardCompactnessLocalOpenBounds AllardWeakSequentialClosure
  AllardCompactnessAssembly AllardCompactnessCentres AllardCompactnessDiagonal
  AllardCompactnessCutSequence AllardCompactnessBlowupVariation
  AllardCompactnessPositiveDensity AllardCompactnessNullBoundaryBall
  AllardLocalIntegralAssembly AllardIntegralVarifoldBlowup.
Print Assumptions allard_6_4_local_open_bound.
Print Assumptions allard_6_4_compact_of_sequential_closure.
Print Assumptions allard_6_4_of_integral_weak_closure.
Print Assumptions allard_6_4_ratio_centres.
Print Assumptions allard_6_4_diagonal.
Print Assumptions allard_6_4_compact_cut_sequence.
Print Assumptions allard_6_4_rescaled_mass_bound.
Print Assumptions allard_6_4_unit_ball_preimage.
Print Assumptions allard_6_4_blowup_variation_rate.
Print Assumptions allard_measure_finite_on_compact_from_open_cover.
Print Assumptions allard_6_4_positive_density.
Print Assumptions allard_6_4_null_boundary_ball.
Print Assumptions allard_6_4_local_integral_from_cuts.
Print Assumptions allard_integral_varifold_blowup.

From Allard Require Import AllardFiniteSecondFormIsometry AllardFiniteMeanCurvatureLocality.
Print Assumptions allard_2_5_1_tangent_linear_isometry.
Print Assumptions allard_2_5_1_second_form_pullback.
Print Assumptions allard_finite_mean_curvature_local_agreement.

From Allard Require Import AllardRadonAgreement AllardSmoothCompactIndicators AllardStationaryPlaneTests
  AllardTangentialTestConstancy AllardTangentialMeasureConstancy.
Print Assumptions allard_radon_agreement_on_open.
Print Assumptions allard_smooth_compact_indicators.
Print Assumptions allard_stationary_plane_directional_integral.
Print Assumptions allard_tangential_test_constancy.
Print Assumptions allard_constant_on_open_of_smooth_tests.

From Allard Require Import AllardSubmanifoldFirstVariation AllardFiniteMeanCurvatureProjector.
Print Assumptions allard_submanifold_first_variation_integral.
Print Assumptions allard_2_5_2_mean_curvature_from_projector.
Print Assumptions allard_2_5_2_mean_curvature_pairing_continuous.

From Allard Require Import AllardStationaryHomothety AllardStationaryPlaneTheorem.
Print Assumptions allard_5_2_2_homothety.
Print Assumptions allard_5_3.

From Allard Require Import AllardRectifiabilityPositive.
Print Assumptions allard_5_5_positive_density_stratum.
Print Assumptions allard_5_5_rectifiable_of_positive_density.

From Allard Require Import AllardCompactnessTheorem AllardLocalFiniteAmbientIntegral.
Print Assumptions allard_6_4_integral_weak_closure.
Print Assumptions allard_6_4.
Print Assumptions allard_finite_local_to_ambient_integral.
Print Assumptions allard_finite_local_to_ambient_stationary.

From Allard Require Import AllardAmbientOpenRestriction.
Print Assumptions allard_ambient_open_restrict_integral.
Print Assumptions allard_ambient_open_restrict_variation.
Print Assumptions allard_ambient_open_restrict_variation_le.
Print Assumptions allard_ambient_open_restrict_weak.

From Allard Require Import AllardFiniteIntegralSum.
Print Assumptions allard_finite_varifold_sum.
Print Assumptions allard_finite_integral_varifold_sum.
Print Assumptions allard_finite_varifold_sum_positive_test.
