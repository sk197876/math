(** Allard (1972), proof of 5.1(1), p. 445.
    The weighted sum of the radial measures defines
    an actual scalar distribution. The derivative
    balance makes it constant. A unit test supported
    in the negative half-line then makes the constant
    zero. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness FiniteCoordinates EuclideanOneCoordinate EuclideanOneNormDifferential
  RealMetricBackground RealNormUP NormMetric Hom Biorthogonal NormOpenDomainLaws NormDifferentialUP OpenFamilyTopologyUP
  NormRegularity NormHigherCurveDerivativeUP NormOpenTopology DirectedSeminormVectorTopology
  OpenFamilyContinuousOperations OpenFamilyFiniteHomSum NormConvexConnected
  CompactSupportFunctionUP Distributions SmoothTestSpaces SmoothTestEvaluation SmoothTestTopology
  DistributionDirectionalDerivative ScalarNormMetricCompleteness ContinuousRealDual
  ScalarIntegralDistribution GlobalDistributionConstancy EllipticPositiveTest EuclideanLebesgueDimensions
  MeasureUP MeasureIntegralUP MeasureIntegralUniqueness RadonMeasureUP MeasurePushforward LatticeL1ApproximationLaws
  MeasureAlmostUP MeasureAlmostBasic MeasureConullZeroIntegral PartialFunctionUP SummableRealFunctionUP SummableRealArithmetic.
From Allard Require Import AllardWeakTopology AllardRadialScalarTransport AllardRadialTestProfiles.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialSignedDistribution.
Variables (R : realType) (I : finType).
Local Notation E := (R_n R 1).
Local Notation P := (@euclidean_inner_productP R 1).
Local Notation N := (inner_norm P).
Local Notation hN := (inner_norm_real_norm P).
Local Notation XN := (real_norm_metric_space hN).
Local Notation S := (real_line_metric R).
Local Notation hS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation e := (@euclidean_one_embed R).
Local Notation KC := (@compactly_supported_continuous_functions R S).
Local Notation U := (@setT E).
Local Notation hU := (fun x : E => fun _ : True => norm_full_domain_interior N x).
Local Notation ES := (@distribution_smooth_space R E R^o N NS hN hS U hU).
Local Notation ev := (@distribution_smooth_value R E R^o N NS hN hS U hU).
Local Notation hE := (@distribution_smooth_laws R E R^o N NS hN hS U hU).
Local Notation D := (@distribution_smooth_derivatives R E R^o N NS hN hS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R E R^o N NS hN hS U hU).
Local Notation DT := (smooth_test_space hE).
Local Notation value := (smooth_test_value hE).
Local Notation SO := (smooth_test_opens hE hD).
Local Notation hSO := (smooth_test_final_topology_laws hE hD).1.
Local Notation DD := (@continuous_real_dual_space R DT SO hSO).
Local Notation eD := (@continuous_real_dual_evaluation R DT SO hSO).
Local Notation d j := (@distribution_test_directional_derivative R E R^o N NS hN hS U hU ES ev hE D hD
  (@coordinate_basis R 1 j)).
Local Notation lambda := (@euclidean_lebesgue_measure R 1).
Variable beta : I -> set S -> \bar R.
Variable c : I -> R.
Hypotheses (measure_beta : forall i, is_measure (beta i)) (radon_beta : forall i, is_radon_measure (beta i)).
Local Notation weighted_value g := (\sum_i c i * radon_value (beta i) g).

(** Allard (1972), proof of 5.1(1), p. 445, and 5.2(2)(b),
    p. 447. A finite linear combination of Radon measures on
    the radius line gives a scalar distribution. *)
Lemma allard_radial_signed_functional :
  exists T : Hom DT R^o,
    open_family_continuous SO (norm_open_family hS) T /\
    forall phi : DT, T phi = weighted_value (fun t : S => value phi (e t)).
Proof.
pose B i := measure_pushforward (e : S -> XN) (beta i).
have choose_T i : exists T : DD, forall phi : DT, is_measure_integral (B i)
    (real_total_integrand (value phi)) ((eD T) phi)%:E.
  have [hm hr] := allard_radial_scalar_transport_radon (measure_beta i) (radon_beta i).
  exact: (@scalar_integral_distribution_exists R E N hN (B i) hm
    (radon_open_measurable hr) (radon_compact_finite hr) ES ev hE D hD).
have [Ti represents] := choice choose_T.
pose T := \sum_i c i *: (eD (Ti i)).
have continuous_T : open_family_continuous SO (norm_open_family hS) T.
  have vector_topology := seminorm_family_vector_topology (norm_single_seminorm_directed hS)
    (norm_open_family_seminorm_laws hS).
  apply: (@open_family_finite_hom_sum_continuous R DT R^o SO (norm_open_family hS) hSO vector_topology I).
  move=> i; change (open_family_continuous SO (norm_open_family hS) (fun phi => c i *: (eD (Ti i)) phi)).
  exact: (@open_family_continuous_scale R DT R^o SO (norm_open_family hS) hSO vector_topology
    (eD (Ti i)) (c i) (continuous_real_dual_member_continuous (Ti i))).
have T_value phi : T phi = weighted_value (fun t : S => value phi (e t)).
  have [_ compact_phi _ _] := allard_radial_profile_of_test phi.
  rewrite /T hom_sumE; apply: eq_bigr=> i _; rewrite hom_scaleE.
  have h := EFin_inj (measure_integral_unique (represents i phi)
    (allard_radial_scalar_transport_value (measure_beta i) (radon_beta i) compact_phi)).
  by rewrite h.
by exists T; split.
Qed.

Theorem allard_radial_signed_distribution_zero :
  (forall i, beta i [set t : S | t < 0] = 0%E) ->
  (forall (theta derivative : R^o -> R^o),
    norm_class_all_orders hS hS setT theta -> KC theta -> KC derivative ->
    (forall t, has_norm_differential NS NS setT theta t (@scalar_coefficient_linear_map R R^o (derivative t))) ->
    weighted_value derivative = 0) ->
  forall theta : R^o -> R^o, norm_class_all_orders hS hS setT theta -> KC theta -> weighted_value theta = 0.
Proof.
move=> negative_null derivative_zero.
have [T [continuous_T T_value]] := allard_radial_signed_functional.
have annihilates i phi : T (d i phi) = 0.
  have [smooth_phi compact_phi compact_d differential_phi] := allard_radial_profile_of_test phi.
  by rewrite (ord1 i) T_value; exact: derivative_zero smooth_phi compact_phi compact_d differential_phi.
have connected_U : @connected XN U.
  apply: (@norm_inner_convex_connected R E N hN U)=> x y _ _ s _ _; exact: Logic.I.
have [alpha [_ constant]] := @global_distribution_annihilating_derivatives_constant R 1 R^o NS hS
  (@scalar_norm_metric_complete R) ES ev hE D hD T continuous_T U (@openT XN) connected_U 0 Logic.I
  (fun i phi _ => annihilates i phi).
have [psi [_ [off_psi mass_psi]]] := @elliptic_positive_unit_test R 1 U hU (e (-2)) 1 ltr01 (subsetT _).
have off_nonnegative t : 0 <= t -> value psi (e t) = 0.
  move=> ht.
  have enough_distance : 1 <= N (e t-e (-2)).
    rewrite euclidean_one_norm_coordinate /euclidean_one_embed !ffunE opprK ger0_norm;
      last exact: addr_ge0 ht (ler0n R 2).
    apply: le_trans (ler1n R 2) _.
    by rewrite -{1}(add0r (2:R)) lerD2r.
  change (@distribution_test_value R E R^o N NS hN hS U hU psi (e t) = 0).
  exact (@off_psi (e t) enough_distance).
have value_zero i : radon_value (beta i) (fun t : S => value psi (e t)) = 0.
  pose f := real_total_integrand (fun t : S => value psi (e t)).
  have zero_ae : measure_almost_everywhere (beta i) [set t : S | partial_function_graph f t 0%E].
    apply: (@measure_null_subset R S (beta i) (measure_beta i) _ [set t : S | t < 0] _ (negative_null i)).
    move=> t outside; change (t < 0); rewrite ltNge; apply/negP=> nonnegative_t.
    apply: outside.
    change (partial_function_graph f t 0%E).
    by rewrite /f real_total_integrand_graph off_nonnegative.
  exact (@radon_valueP R S (beta i) _ 0 (@measure_almost_zero_integral R S (beta i) (measure_beta i) f zero_ae)).
have T_psi : T psi = 0 by rewrite T_value big1 // => i _; rewrite value_zero mulr0.
have alpha_scale t : alpha t = alpha 1 * t.
  rewrite -{1}(mulr1 t).
  change (hom_as_linear alpha (t *: (1 : R^o)) = alpha 1 * t).
  by rewrite linearZ; change (t * alpha 1 = alpha 1 * t); rewrite mulrC.
have constant_psi := constant psi (subsetT _).
have alpha_action phi : (fun x => alpha (value phi x)) = (fun x => alpha 1 * value phi x).
  by apply: funext=> x; rewrite alpha_scale.
rewrite alpha_action T_psi in constant_psi.
have alpha_one := EFin_inj (measure_integral_unique
  (real_total_integral_scale (euclidean_lebesgue_is_measure R 1) (alpha 1) mass_psi) constant_psi).
rewrite mulr1 in alpha_one.
move=> theta smooth_theta compact_theta.
have [phi values_phi] := allard_radial_test_of_profile smooth_theta compact_theta.
have constant_phi := constant phi (subsetT _).
have values_zero : (fun x => alpha (value phi x)) = (fun _ : E => (0:R)).
  by apply: funext=> x; rewrite alpha_scale alpha_one mul0r.
rewrite values_zero in constant_phi.
have h := EFin_inj (measure_integral_unique constant_phi (real_total_zero_integral (euclidean_lebesgue_is_measure R 1))).
have eq_values : (fun t : S => value phi (e t)) = theta by apply: funext=> t; exact: values_phi.
by rewrite T_value eq_values in h.
Qed.

End RadialSignedDistribution.
