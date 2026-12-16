(** OpenAI (2026), proof of Proposition 4.3.
    Comparison of the individual components of the signed
    measure against a nonnegative compact test. *)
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
  ContactDomination ContactSignedBound ContactMassOrder
  ContactCombination.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Components.
Variables (R : realType) (X : metricType R).
Local Notation measure := (set X -> \bar R).
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation V := (@radon_value R X).
Variables N H rho P Q F : measure.
Variable q : R.
Local Notation tau := (@aer_contact_total R X rho P Q).
Hypotheses (mn : is_measure N) (rn : is_radon_measure N)
  (mh : is_measure H) (rh : is_radon_measure H)
  (mr : is_measure rho) (rr : is_radon_measure rho)
  (mp : is_measure P) (rp : is_radon_measure P)
  (mq : is_measure Q) (rq : is_radon_measure Q)
  (mf : is_measure F) (rf : is_radon_measure F).
Hypothesis qp : 0 <= q.
Hypothesis order : @aer_contact_mass_order R X N H rho q.
Hypothesis far : forall S, (F S <= P S)%E.

(** Source for [aer_contact_components]: blueprint eq:ct:node-hypotheses,
    eq:ct:nearhit-scalar and eq:ct:nearhit-cost. In particular
    this applies to a Gaussian multiplied by a nonnegative
    compactly supported cut-off. *)
Theorem aer_contact_components (w : X -> R) :
    K w -> (forall z, 0 <= w z) ->
    [ /\ 0 <= V Q w, 0 <= V F w <= V P w,
      `|V N w - q * V H w| + V P w + V Q w <= V tau w,
      V P w <= V tau w & V N w - q * V H w <= V tau w ].
Proof.
move=> kw wp.
have pf : positive_function_lattice K w by split.
have defect := (@aer_contact_mass_order_tests R X N H rho q
  mn rn mh rh qp mr rr).2 order w pf.
have bound := @aer_contact_test_order R X F P mf rf mp rp far w pf.
have d := radon_value_nonnegative mr rr kw wp.
have p := radon_value_nonnegative mp rp kw wp.
have u := radon_value_nonnegative mq rq kw wp.
have v := radon_value_nonnegative mf rf kw wp.
have m := le_trans (ler_norm _) defect.
rewrite (@aer_contact_total_test R X rho P Q mr rr mp rp mq rq w pf).
split=> //; first by rewrite v bound.
- exact (lerD (lerD defect (lexx _)) (lexx _)).
- by lra.
by lra.
Qed.
End Components.
