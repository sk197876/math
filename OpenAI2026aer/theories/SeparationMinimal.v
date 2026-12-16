(** OpenAI (2026), Proposition 4.3. Minimality of the
    variation and changes of coordinates. *)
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
  FunctionLatticeSeminormUP DaniellIntegralUP CompactDaniellTotalVariation
  CompactUniformNorm DaniellIntegralNegation DaniellIntegralAlgebra.
From Allard Require Import AllardRadonMeasures AllardWeakTopology
  AllardVarifoldScalings.
From OpenAI2026aer Require Import TotalVariation MassVariation
  ContactDomination.

From Federer Require Import DaniellVectorLinearity.
From OpenAI2026aer Require Import VariationOpen ContactMassOrder ContactSignedBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section SeparationMinimal.
Variables (R : realType) (X : metricType R).
Local Notation measure := (set X -> \bar R).
Local Notation value := (@radon_value R X).
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation pos := (positive_function_lattice K).

Variables (N H rho : measure) (q : R).
Hypotheses (mn : is_measure N) (rn : is_radon_measure N)
  (mh : is_measure H) (rh : is_radon_measure H) (qp : 0 <= q).
Local Notation M := (aer_mass_action mn rn mh rh q).
Hypothesis tv : aer_total_variation M rho.

(** Source for [aer_separation_minimal]: blueprint
    eq:st:variation and eq:ct:node-hypotheses. Any Radon
    measure dominating both differences dominates the
    variation, on every set. *)
Theorem aer_separation_minimal (sigma : measure) :
  is_measure sigma -> is_radon_measure sigma ->
  @aer_contact_mass_order R X N H sigma q ->
  forall B, (rho B <= sigma B)%E.
Proof.
move=> ms rs order.
have bound := (@aer_contact_mass_order_tests R X N H sigma q mn rn mh rh qp ms rs).2 order.
have lin := vector_daniell_integral_linear (compact_support_vector_lattice R X)
  (aer_mass_daniell mn rn mh rh qp).
have cmp f (pf : pos f) : `|M f| <= 1 * value sigma f.
  rewrite mul1r (aer_mass_action_value mn rn mh rh q pf.1
    (radon_value_integral mn rn pf.1) (radon_value_integral mh rh pf.1)).
  exact (bound f pf).
have [mu [v le]] := @aer_contact_source_variation R X M sigma 1 ms rs ltr01 lin cmp.
move=> B; by rewrite (aer_total_variation_unique tv v) -[leRHS]mul1e.
Qed.

(** Source for [aer_separation_mass_transport]: blueprint
    eq:st:scaling and eq:ct:node-hypotheses. The map on
    sets can incorporate the restriction to a subchart. *)
Theorem aer_separation_mass_transport (U : set X -> set X)
    (N0 H0 : measure) :
  (forall B, N0 B = N (U B)) -> (forall B, H0 B = H (U B)) ->
  @aer_contact_mass_order R X N0 H0 (rho \o U) q.
Proof.
move=> n h B.
rewrite n h /=.
exact (@aer_contact_mass_variation_order R X N H rho q mn rn mh rh qp tv (U B)).
Qed.
End SeparationMinimal.
