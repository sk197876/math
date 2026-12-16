(** OpenAI (2026), proof of Proposition 4.3.
    Localisation requires domination of the variation
    on all sets. It suffices to compare compact tests. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MeasureUP MeasureBasic
  RadonMeasureUP MeasureIntegralUP SummableRealFunctionUP
  MeasureIntegralUniqueness RadonCompactScalarIntegral FunctionLatticeUP
  CompactSupportFunctionUP CompactSupportFunctionLattice VectorVariationSupremum
  ExtendedRealBoundsUP MonotoneDaniellIntegralUP
  ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic
  TopologicalBorel BorelRegularMeasureUP RadonBorelRegularity
  MeasureIntegralGraphEquivalence FiniteDominatedNonnegativeIntegral
  RadonPositiveCompactComparison SubgraphRadonMeasureSum
  VariationMeasureIntegral MeasureBinaryAddition MeasureScaleIntegral
  VectorFunctionLattice CompactSupportRieszRepresentation
  FunctionLatticeSeminormUP DaniellIntegralUP CompactDaniellTotalVariation.
From Allard Require Import AllardRadonMeasures AllardWeakTopology
  AllardVarifoldScalings.
From OpenAI2026aer Require Import TotalVariation MassVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Domination.
Variables (R : realType) (X : metricType R).
Local Notation measure := (set X -> \bar R).
Local Notation value := (@radon_value R X).
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation pos := (positive_function_lattice K).
Variables mu nu : measure.
Hypotheses (mm : is_measure mu) (rm : is_radon_measure mu)
  (mn : is_measure nu) (rn : is_radon_measure nu).

(** Source for [aer_contact_set_order]: blueprint eq:st:variation
    and Federer (1969), 2.5.14, p. 107. A comparison on
    nonnegative compact tests holds on all sets. *)
Lemma aer_contact_set_order (b : R) :
    0 < b ->
    (forall f, pos f -> value mu f <= b*value nu f) ->
    forall S, (mu S <= b%:E * nu S)%E.
Proof.
move=> bp cmp.
have mb := measure_scale_is_measure mn bp.
have rb := measure_scale_radon mn rn bp.
apply: (@radon_positive_compact_integral_comparison R X mu (measure_scale b nu)
  mm mb rm rb (value mu) (fun f => b*value nu f))=> // f pf.
- exact (radon_value_integral mm rm pf.1).
rewrite EFinM; exact (@measure_scale_integral R X nu mn b bp _ _
  (radon_value_integral mn rn pf.1)).
Qed.

(** Source for [aer_contact_test_order]: blueprint eq:st:variation.
    Test the set inequality after restriction and translation. *)
Lemma aer_contact_test_order :
    (forall S, (mu S <= nu S)%E) ->
    forall f, pos f -> value mu f <= value nu f.
Proof.
move=> cmp f pf.
pose F := fun x => ((f x)%:E : extended_real_line R).
have it : is_measure_integral nu (partial_function_total F) (value nu f)%:E.
  apply: (@measure_integral_graph_equivalent R X nu _ _ _ _
    (radon_value_integral mn rn pf.1))=> x z.
  exact: real_total_integrand_graph.
have ir : is_measure_integral mu (partial_function_total F) (value mu f)%:E.
  apply: (@measure_integral_graph_equivalent R X mu _ _ _ _
    (radon_value_integral mm rm pf.1))=> x z.
  exact: real_total_integrand_graph.
have fp x : (0 <= F x)%E by rewrite /F lee_fin; exact: pf.2.
have one S : (mu S <= 1%:E * nu S)%E by rewrite mul1e; exact: cmp.
have [v [iv [_ le]]] := @finite_dominated_nonnegative_integral R X nu mu
  mn mm (radon_borel_regular mn rn) F (value nu f) 1 ltr01
  (@borel_regular_borel_measurable R X mu mm (radon_borel_regular mm rm)) one fp it.
by rewrite (measure_integral_unique iv ir) mul1e lee_fin in le.
Qed.

(** Source for [aer_contact_test_sum]: blueprint eq:ct:node-hypotheses.
    Evaluation on the sum of two positive measures. *)
Lemma aer_contact_test_sum f : pos f ->
    value (fun S => (mu S + nu S)%E) f = value mu f + value nu f.
Proof.
move=> pf.
exact (radon_valueP (@variation_measure_real_integral R X mu nu mm mn f _ _
  pf.2 (radon_value_integral mm rm pf.1) (radon_value_integral mn rn pf.1))).
Qed.

(** Source for [aer_contact_test_scale]: blueprint eq:ct:node-hypotheses.
    The same scalar multiplies all component measures. *)
Lemma aer_contact_test_scale b f : 0 < b -> K f ->
    value (measure_scale b mu) f = b*value mu f.
Proof.
move=> bp kf; apply: radon_valueP.
rewrite EFinM; exact (@measure_scale_integral R X mu mm b bp _ _
  (radon_value_integral mm rm kf)).
Qed.
End Domination.
