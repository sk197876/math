(** OpenAI (2026), Lemma 5.1. The high-charge set on the base. *)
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
  ContactDomination ContactSignedBound ContactMassOrder ContactCombination ExcessHull.

From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric EuclideanLebesgueDimensions MeasureRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section ExcessProtection.
Variables (R : realType) (m : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation measure := (set Y -> \bar R).
Variables N H rho P Q : measure.
Variables q C h a : R.
Local Notation tau := (@aer_contact_total R Y rho P Q).

(** Source for [aer_excess_split]: blueprint ex:bottom.
    The parameter a is the threshold paid for by the
    exceptional set. On the complement only a multiple
    h of the tilt remains in the signed estimate. *)
Definition aer_excess_split :=
  exists E0 : set Y, [ /\ borel_set E0,
    (forall Z, Z `<=` E0 -> (a%:E * vol Z <= tau Z)%E) &
    forall Z, borel_set Z -> Z `<=` ~` E0 ->
      ((2:R)%:E * N Z <= (2*q)%:E * H Z +
        (1+h)%:E * P Z + C%:E * Q Z)%E ].

End ExcessProtection.

Section SplitIncrease.
Variables (R : realType) (m : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation measure := (set Y -> \bar R).
Variables N H rho P Q : measure.
Variables q C h a : R.
Local Notation tau := (@aer_contact_total R Y rho P Q).

(** Source for [aer_excess_split_increase]: blueprint ex:bottom.
    The curvature coefficient is fixed by the induction,
    independently of a and of the bottom scale. *)
Lemma aer_excess_split_increase (C1 : R) :
    is_measure Q -> C <= C1 ->
    aer_excess_split N H rho P Q q C h a ->
    aer_excess_split N H rho P Q q C1 h a.
Proof.
move=> mq le [E0 [be pay good]]; exists E0; split=> // Z bz sub.
apply: (le_trans (good _ bz sub)).
apply: leeD2l; by apply: (lee_wpmul2r (measure_nonnegative mq _)); rewrite lee_fin.
Qed.
End SplitIncrease.
