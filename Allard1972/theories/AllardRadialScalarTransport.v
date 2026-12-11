(** Allard (1972), proof of 5.1(1), p. 445.
    Transport the original scalar measures onto the
    one-dimensional Euclidean test domain of Federer
    4.1.4. The integral value is unchanged by the
    one-coordinate isometry. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness FiniteCoordinates EuclideanOneCoordinate EuclideanScalarCurveEmbedding
  EuclideanDistributionMeasureContext FiniteNormEquivalence NormMetricScaleContinuity
  RealMetricBackground RealNormUP NormMetric CompactSupportFunctionUP
  MeasureUP MeasureIntegralUP MeasurePushforward ProperMapUP RadonProperPushforward RadonMeasureUP
  InjectivePushforwardIntegral MeasureIntegralGraphEquivalence SummableRealFunctionUP
  PartialFunctionUP PartialFunctionPrecomposition.
From Allard Require Import AllardWeakTopology.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialScalarTransport.
Variable R : realType.
Local Notation P := (@euclidean_inner_productP R 1).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation hN := (inner_norm_real_norm P).
Local Notation XN := (real_norm_metric_space hN).
Local Notation S := (real_line_metric R).
Local Notation e := (@euclidean_one_embed R).
Local Notation p := (@euclidean_one_project R).
Variable beta : set S -> \bar R.
Hypotheses (measure_beta : is_measure beta) (radon_beta : is_radon_measure beta).
Local Notation B := (measure_pushforward (e : S -> XN) beta).

Theorem allard_radial_scalar_transport_radon : is_measure B /\ is_radon_measure B.
Proof.
have continuous_e : continuous (e : S -> XN).
  have continuous_eX : continuous (e : S -> X).
    apply: (@metric_fixed_lipschitz_continuous R S X e 1 ler01)=> u v.
    by rewrite euclidean_one_scalar_isometry mul1r.
  move=> t; exact: (continuous_comp (continuous_eX t) (@euclidean_distribution_inner_to_norm R 1 (e t))).
have continuous_p : continuous (p : XN -> S).
  have continuous_pX : continuous (p : X -> S).
    apply: (@metric_fixed_lipschitz_continuous R X S p 1 ler01)=> u v.
    by rewrite -euclidean_one_scalar_isometry !euclidean_one_projectK mul1r.
  move=> x; exact: (continuous_comp (@euclidean_distribution_norm_to_inner R 1 x) (continuous_pX x)).
have proper_e : is_proper_map (e : S -> XN).
  move=> K compact_K.
  have -> : (e : S -> XN) @^-1` K = (p : XN -> S) @` K.
    apply/seteqP; split=> t.
    - move=> ht; exists (e t); first exact: ht.
      exact: euclidean_one_embedK.
    - by move=> [x hx <-]; change (K (e (p x))); rewrite euclidean_one_projectK.
  exact: continuous_compact (continuous_subspaceT continuous_p) compact_K.
split; first exact: measure_pushforward_is_measure measure_beta.
apply: (@proper_continuous_radon_pushforward R S XN beta measure_beta radon_beta e
  (@metric_hausdorff R XN) _ continuous_e proper_e).
exact: (@finite_norm_locally_compact R (R_n R 1) 1 (@coordinate_basis R 1) (@coordinate_basisP R 1) N hN).
Qed.

Theorem allard_radial_scalar_transport_value (f : XN -> R) :
  compactly_supported_continuous_functions (fun t : S => f (e t)) ->
  is_measure_integral B (real_total_integrand f)
    (radon_value beta (fun t : S => f (e t)))%:E.
Proof.
move=> compact_f.
have original := radon_value_integral measure_beta radon_beta compact_f.
apply: (proj1 (@injective_pushforward_integral_iff R S XN beta measure_beta e
  (real_total_integrand f) (can_inj (@euclidean_one_embedK R)) _)).
apply: (measure_integral_graph_equivalent _ original)=> t v.
change (partial_function_graph (real_total_integrand (fun t : S => f (e t))) t v <->
  partial_function_graph (real_total_integrand f) (e t) v).
by rewrite !real_total_integrand_graph.
Qed.

End RadialScalarTransport.
