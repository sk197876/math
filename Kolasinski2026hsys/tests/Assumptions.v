(** Assumptions audit of the principal theorems of Kolasinski2026. *)

(** 2.1, 2.5, 2.7, 2.8 and 4.4. *)
From Kolasinski2026 Require Import HsysNotationFacts HsysHadamard
  HsysDistortionSet HsysOde.
Print Assumptions hsys_J_norm.
Print Assumptions hsys_operator_norm_le.
Print Assumptions hsys_sv_one.
Print Assumptions hsys_rank_one_allard.
Print Assumptions hsys_rank_one_gradient.
Print Assumptions hsys_hadamard_amgm.
Print Assumptions hsys_hadamard_amgm_div.
Print Assumptions hsys_hadamard_smallest_mul.
Print Assumptions hsys_hadamard_smallest.
Print Assumptions hsys_Y_Psi.
Print Assumptions hsys_Psi_properties.
Print Assumptions hsys_Psi_dgpr_hypotheses.
Print Assumptions hsys_Psi_map_le.
Print Assumptions hsys_ode.
Print Assumptions hsys_ode_b0.

(** 3.2, 3.3, 3.4 and 4.1. *)
From Kolasinski2026 Require Import HsysVariationMeasure HsysDgpr
  HsysDgprVariation HsysPushSetting HsysDaniellRadon HsysPushMeasure.
Print Assumptions hsys_3_2_1.
Print Assumptions hsys_3_2_2.
Print Assumptions hsys_variation_measure_eq.
Print Assumptions hsys_4_1_bound.
Print Assumptions hsys_4_1.
Print Assumptions hsys_mu_daniell.
Print Assumptions hsys_daniell_radon_eq.
Print Assumptions hsys_3_4_open.
Print Assumptions hsys_3_4_image.
Print Assumptions hsys_3_4_1.
From Kolasinski2026 Require Import HsysPushSummable.
Print Assumptions hsys_push_density_summable.
Print Assumptions hsys_push_hypotheses_of_weak_solution.

(** 3.3 and 3.4(2). *)
From Kolasinski2026 Require Import HsysMapContinuity HsysPushBounds.
Print Assumptions hsys_J_continuous.
Print Assumptions hsys_AAstar_continuous.
Print Assumptions hsys_3_4_2_Sigma.
Print Assumptions hsys_3_4_2_tau.
Print Assumptions hsys_3_4_2_Sigma_sup.
Print Assumptions hsys_3_4_2_tau_sup.

(** 2.8, second and last paragraphs; 4.4 through Federer 2.9.19; the
    cut-off of 4.6. *)
From Kolasinski2026 Require Import HsysDistortionImage HsysCutoff.
Print Assumptions hsys_Y_condition_KS.
Print Assumptions hsys_sv_one_le_trace.
Print Assumptions hsys_ode_integral.
Print Assumptions hsys_ode_derivative_lower.
Print Assumptions hsys_ode_core.
Print Assumptions hsys_cutoff.
Print Assumptions hsys_cutoff_class_infinity.

(** 3.4(1) for open sets, along the text. *)
From Kolasinski2026 Require Import HsysPushMeasure.
Print Assumptions hsys_3_4_open_integral.

(** 2.1 (the space C^1_c), 2.2, 3.7 and 3.8. *)
From Kolasinski2026 Require Import HsysC1c HsysSeparable HsysSphereValues
  HsysRegular.
Print Assumptions hsys_C1c_product.
Print Assumptions hsys_test_C1c.
Print Assumptions hsys_C1c_separable.
Print Assumptions hsys_beta_vanish.
Print Assumptions hsys_K_compact.
Print Assumptions hsys_K_compact_norm.
Print Assumptions hsys_regular_identity.

(** 3.10 (lem:structure), with the rectifiability of M of Option R. *)
From Kolasinski2026 Require Import HsysStructureCutoff HsysStructureArea
  HsysStructureReduce HsysStructureDensity HsysStructureRectifiable
  HsysStructureIdentities HsysStructure.
Print Assumptions hsys_structure_cutoff.
Print Assumptions hsys_structure_area_nonnegative.
Print Assumptions hsys_structure_area_summable.
Print Assumptions hsys_structure_A_mu.
Print Assumptions hsys_structure_A_Sigma.
Print Assumptions hsys_structure_theta0_integral.
Print Assumptions hsys_structure_M.
Print Assumptions hsys_structure_M_rectifiable.
Print Assumptions hsys_structure_identity_mu.
Print Assumptions hsys_structure_identity_Sigma.
Print Assumptions hsys_3_10.

(** 3.1 (Borel representatives), the cut-off of 4.6, and the proof of 4.7
    after the lower mass bound. *)
From Kolasinski2026 Require Import HsysRadialCutoff HsysBorelRepresentatives
  HsysBoundedPsi HsysBoundedPacking HsysBoundedTail.
Print Assumptions hsys_4_6_cutoff.
Print Assumptions hsys_borel_representatives.
Print Assumptions hsys_4_7_of_borel.
Print Assumptions hsys_4_7_psi.
Print Assumptions hsys_support_packing.
Print Assumptions hsys_4_7_support_bounded.
Print Assumptions hsys_4_7_alt.
Print Assumptions hsys_4_7_from_lower_mass.

(** 3.6(1) (eq:sphere:test) and the boundedness of [t ↦ Σ_t(Dg) - τ_t(g)]
    on J. *)
From Kolasinski2026 Require Import HsysSphereTest.
Print Assumptions hsys_3_6_test.
Print Assumptions hsys_3_6_test_bounded.

(** 3.8: uniqueness of the map v for a regular radius; the trace identity in
    the proof of 3.6. *)
From Kolasinski2026 Require Import HsysRegularUnique HsysSphereTestIdentity.
Print Assumptions hsys_sphere_open_positive.
Print Assumptions hsys_regular_unique.
Print Assumptions hsys_trace_comp_swap.
Print Assumptions hsys_trace_identity.

(** 4.6 (lem:lower-mass), the linearity of Σ_ρ and τ_ρ used in its proof,
    and 4.7 from the existence of regular radii (3.6). *)
From Kolasinski2026 Require Import HsysPushLinear HsysLowerMassFunctionals
  HsysLowerMassBound HsysLowerMass HsysBounded.
Print Assumptions hsys_Sigma_value_add.
Print Assumptions hsys_tau_value_add.
Print Assumptions hsys_lower_mass_rep.
Print Assumptions hsys_lower_mass_divergence.
Print Assumptions hsys_lower_mass_nu_bound.
Print Assumptions hsys_lower_mass_step.
Print Assumptions hsys_4_6.
Print Assumptions hsys_4_7_from_regular_radii.

(** 3.6, second part (lem:sphere): almost every radius in J carries a map v
    as in 3.6, and every interval (ρ, 1) contains a regular radius. *)
From Kolasinski2026 Require Import HsysSpherePolar HsysSphereContinuity
  HsysSphereRegularise HsysSphereAe HsysSphereTrace HsysSphereRepresentative
  HsysSphere.
Print Assumptions hsys_polar_ball.
Print Assumptions hsys_Sigma_tau_continuous.
Print Assumptions hsys_gt_7_2_interval.
Print Assumptions hsys_3_6_sphere_ae.
Print Assumptions hsys_trace_continuous.
Print Assumptions hsys_sphere_representative_ae.
Print Assumptions hsys_sphere_power_summable.
Print Assumptions hsys_sphere_extend.
Print Assumptions hsys_3_6_sphere.
Print Assumptions hsys_regular_above.

(** 4.7 (thm:bounded), the principal theorem. *)
From Kolasinski2026 Require Import HsysTheorem47.
Print Assumptions hsys_theorem_4_7.

(** 3.6, fourth paragraph: Hölder's inequality gives the summability of
    |Du|^{n-1} on spheres. *)
From Kolasinski2026 Require Import HsysSphereIntegrand.
Print Assumptions hsys_hom_norm_pred_holder.
