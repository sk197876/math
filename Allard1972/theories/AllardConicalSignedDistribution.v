(** Allard (1972), proof of 5.2(2)(b), p. 447.
    The finite signed combination of radial measures
    whose derivative vanishes on the open radial interval
    is a constant multiple of Lebesgue measure there.
    This is the local form of Federer's 4.1.4. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness FiniteCoordinates EuclideanOneCoordinate EuclideanScalarCurveEmbedding
  ScalarEuclideanApproximateLimits EuclideanDistributionMeasureContext EuclideanScalarCoordinateMaps
  RealMetricBackground RealNormUP NormMetric Hom NormOpenDomainLaws NormDifferentialUP
  NormRegularity NormHigherCurveDerivativeUP NormMetricScaleContinuity NormConvexConnected
  OpenFamilyTopologyUP NormOpenTopology CompactSupportFunctionUP
  Distributions SmoothTestSpaces SmoothTestEvaluation SmoothFunctionSupport SmoothTestTopology
  DistributionDirectionalDerivative ScalarNormMetricCompleteness GlobalDistributionConstancy
  EuclideanLebesgueDimensions EuclideanLebesgue LebesgueScalarMeasure IntervalBumpFunctions
  MeasureUP MeasureIntegralUP MeasureIntegralUniqueness RadonMeasureUP MeasurePushforward
  SummableRealFunctionUP SummableRealArithmetic.
From Allard Require Import AllardWeakTopology AllardRadialScalarTransport AllardRadialTestProfiles
  AllardRadialSignedDistribution AllardRadialDerivativeCumulative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConicalSignedDistribution.
Variables (R : realType) (I : finType).
Local Notation E := (R_n R 1).
Local Notation IP := (@euclidean_inner_productP R 1).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation XN := (real_norm_metric_space hN).
Local Notation S := (real_line_metric R).
Local Notation hS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation e := (@euclidean_one_embed R).
Local Notation p := (@euclidean_one_project R).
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
Local Notation support := (@smooth_function_support R E R^o N hN U DT value).
Local Notation d j := (@distribution_test_directional_derivative R E R^o N NS hN hS U hU ES ev hE D hD
  (@coordinate_basis R 1 j)).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation lambda := (@euclidean_lebesgue_measure R 1).
Variables (beta : I -> set S -> \bar R) (c : I -> R) (a b : R).
Local Notation interval := [set t : S | a < t < b].
Local Notation weighted_value g := (\sum_i c i * radon_value (beta i) g).

Theorem allard_5_2_2_radial_distribution_constant :
  a < b -> (forall i, is_measure (beta i)) -> (forall i, is_radon_measure (beta i)) ->
  (forall (theta derivative : R^o -> R^o),
    norm_class_all_orders hS hS setT theta -> KC theta -> KC derivative ->
    real_function_support theta `<=` interval ->
    (forall t, has_norm_differential NS NS setT theta t (@scalar_coefficient_linear_map R R^o (derivative t))) ->
    weighted_value derivative = 0) ->
  exists d0 : R, forall theta : R^o -> R^o,
    norm_class_all_orders hS hS setT theta -> KC theta -> real_function_support theta `<=` interval ->
    weighted_value theta = d0 * radon_value L theta.
Proof.
move=> ab measure_beta radon_beta derivative_zero.
have [T [continuous_T T_value]] := @allard_radial_signed_functional R I beta c measure_beta radon_beta.
pose A : set XN := (p : XN -> S) @^-1` interval.
have p_inner : continuous (p : X -> S).
  apply: (@metric_fixed_lipschitz_continuous R X S _ 1 ler01)=> u v.
  by rewrite euclidean_one_project_isometry mul1r.
have interval_open : open interval.
  rewrite openE=> t /andP [a_t t_b].
  apply: (metricType_numDomainType.nbhs_mdistP t interval).2.
  exists (Num.min (t-a) (b-t)).
    change (0 < Num.min (t-a) (b-t)); by rewrite lt_min !subr_gt0 a_t t_b.
  move=> u; change (`|t-u| < Num.min (t-a) (b-t) -> a < u < b).
  rewrite lt_min=> /andP [ua ub].
  apply/andP; split.
  - have h := le_lt_trans (ler_norm (t-u)) ua; lra.
  - rewrite -normrN opprB in ub.
    have h := le_lt_trans (ler_norm (u-t)) ub; lra.
have open_A : open A.
  apply: (@open_comp XN S p interval); last exact: interval_open.
  by move=> x _; exact: (continuous_comp (@euclidean_distribution_norm_to_inner R 1 x) (@p_inner x)).
have connected_A : connected A.
  apply: (@norm_inner_convex_connected R E N hN A)=> x y /andP [ax xb] /andP [ay yb] t t0 t1.
  change (is_true (a < euclidean_scalar_coordinate_map ord0 ((1-t) *: x+t *: y) < b)).
  have join : euclidean_scalar_coordinate_map ord0 ((1-t) *: x+t *: y) = (1-t) * p x+t * p y.
    by rewrite linearD !linearZ.
  rewrite join.
  case: (eqVneq t 0)=> [->|tn]; first by rewrite subr0 mul1r mul0r addr0 ax xb.
  have tp : 0 < t by rewrite lt_neqAle eq_sym tn t0.
  have left0 : 0 <= 1-t by rewrite subr_ge0.
  have ay' : t*a < t * p y by rewrite ltr_pM2l.
  have yb' : t * p y < t*b by rewrite ltr_pM2l.
  have ad := ler_ltD (ler_wpM2l left0 (ltW ax)) ay'.
  have bd := ler_ltD (ler_wpM2l left0 (ltW xb)) yb'.
  rewrite -[in ltLHS]mulrDl subrK mul1r in ad.
  rewrite -[in ltRHS]mulrDl subrK mul1r in bd.
  by rewrite ad bd.
have anchor : A (e ((a+b)/2)).
  change (is_true (a < p (e ((a+b)/2)) < b)); rewrite euclidean_one_embedK.
  apply/andP; split; lra.
have continuous_e : continuous (e : S -> XN).
  have e_inner : continuous (e : S -> X).
    apply: (@metric_fixed_lipschitz_continuous R S X _ 1 ler01)=> u v.
    by rewrite euclidean_one_embed_isometry mul1r.
  move=> t; exact: (continuous_comp (@e_inner t) (@euclidean_distribution_inner_to_norm R 1 (e t))).
have annihilates j (phi : DT) : support phi `<=` A -> T (d j phi) = 0.
  move=> support_A.
  have [smooth_phi compact_phi compact_d differential_phi] := allard_radial_profile_of_test phi.
  have closed_support : @closed XN (support phi).
    rewrite /smooth_function_support.
    exact: (@closedI XN setT _ (@closedT XN) (@closed_closure XN _)).
  have closed_pre : closed ((e : S -> XN) @^-1` support phi).
    exact: (@preimage_closed S XN e _ (fun t _ => @continuous_e t) closed_support).
  have pull_support : real_function_support (fun t : S => value phi (e t)) `<=` ((e : S -> XN) @^-1` support phi).
    apply: (@real_function_support_in_closed_set R S _ _ closed_pre)=> t outside.
    case: (pselect (value phi (e t) = 0))=> // nonzero.
    by exfalso; apply: outside; exact: smooth_function_nonzero_in_support Logic.I nonzero.
  have local_phi : real_function_support (fun t : S => value phi (e t)) `<=` interval.
    move=> t ht; have in_A := support_A (e t) (pull_support t ht).
    change (interval (p (e t))) in in_A.
    by rewrite euclidean_one_embedK in in_A.
  rewrite (ord1 j) T_value; exact: derivative_zero smooth_phi compact_phi compact_d local_phi differential_phi.
have [alpha [_ constant]] := @global_distribution_annihilating_derivatives_constant R 1 R^o NS hS
  (@scalar_norm_metric_complete R) ES ev hE D hD T continuous_T A open_A connected_A _ anchor annihilates.
exists (alpha 1)=> theta smooth_theta compact_theta support_interval.
have [phi [values_phi support_phi]] := allard_radial_supported_test_of_profile smooth_theta compact_theta.
have support_A : support phi `<=` A.
  move=> x hx; have [t supp <-] := support_phi x hx.
  change (interval (p (e t))); rewrite euclidean_one_embedK; exact: support_interval.
have alpha_scale t : alpha t = alpha 1 * t.
  rewrite -{1}(mulr1 t).
  change (hom_as_linear alpha (t *: (1 : R^o)) = alpha 1 * t).
  by rewrite linearZ; change (t * alpha 1 = alpha 1 * t); rewrite mulrC.
have alpha_action : (fun x : E => alpha (value phi x)) = (fun x : E => alpha 1 * value phi x).
  by apply: funext=> x; exact: alpha_scale.
have phi_acts := constant phi support_A.
rewrite alpha_action in phi_acts.
have [_ compact_phi _ _] := allard_radial_profile_of_test phi.
have transport := @allard_radial_scalar_transport_value R L (@lebesgue_scalar_is_measure R)
  (allard_scalar_lebesgue_radon R) (value phi) compact_phi.
have L_vector : lambda = measure_pushforward (e : S -> XN) L.
  exact: (@positive_euclidean_lebesgue_first R).
rewrite -L_vector in transport.
have scaled := real_total_integral_scale (euclidean_lebesgue_is_measure R 1) (alpha 1) transport.
have trace := EFin_inj (measure_integral_unique phi_acts scaled).
have eq_values : (fun t : S => value phi (e t)) = theta by apply: funext=> t; exact: values_phi.
by rewrite T_value eq_values in trace.
Qed.

End ConicalSignedDistribution.
