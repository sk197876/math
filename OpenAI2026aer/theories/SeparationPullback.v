(** OpenAI (2026), Proposition 4.3. Variation under restriction
    and a change of coordinates. *)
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

From Federer Require Import MeasurePushforward ProperMapUP RadonProperPushforward.
From OpenAI2026aer Require Import SeparationMinimal.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section SeparationPullback.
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
Variables (N0 H0 sigma : measure).
Hypotheses (mn0 : is_measure N0) (rn0 : is_radon_measure N0)
  (mh0 : is_measure H0) (rh0 : is_radon_measure H0).
Hypothesis tv0 : aer_total_variation (aer_mass_action mn0 rn0 mh0 rh0 q) sigma.

(** Source for [aer_separation_restrict_variation]: blueprint
    eq:st:variation and eq:ct:node-hypotheses. The compact
    patch may be reduced before passing to the unit ball.
    The boundary of the new patch need not be null. *)
Theorem aer_separation_restrict_variation (U : set X -> set X) :
  (forall B, U B `<=` B) ->
  (forall B, N0 B = N (U B)) -> (forall B, H0 B = H (U B)) ->
  forall B, (sigma B <= rho B)%E.
Proof.
move=> sub ni hi.
have mr := aer_total_measure tv.
apply: (@aer_separation_minimal R X N0 H0 sigma q mn0 rn0 mh0 rh0 qp tv0
  rho mr (aer_total_radon tv))=> B.
have [first second] := @aer_separation_mass_transport R X N H rho q
  mn rn mh rh qp tv U N0 H0 ni hi B.
have cmp := measure_mono mr (sub B).
split; [exact (le_trans first (leeD cmp (lexx _))) |
  exact (le_trans second (leeD cmp (lexx _)))].
Qed.

(** Source for [aer_separation_push_variation]: blueprint
    eq:st:scaling. The two estimates for mutually inverse
    dilations will give equality on the smaller chart. *)
Theorem aer_separation_push_variation (p : X -> X) :
  continuous p -> is_proper_map p ->
  (forall B, N0 B = N (p @^-1` B)) -> (forall B, H0 B = H (p @^-1` B)) ->
  forall B, (sigma B <= rho (p @^-1` B))%E.
Proof.
move=> cp prop ni hi.
have mr := aer_total_measure tv.
have rr := aer_total_radon tv.
have order := @aer_separation_mass_transport R X N H rho q mn rn mh rh qp tv
  (fun B => p @^-1` B) N0 H0 ni hi.
have mp := @measure_pushforward_is_measure R X X p rho mr.
have rp := @proper_continuous_radon_pushforward R X X rho mr rr p
  (radon_hausdorff rr) (radon_locally_compact rr) cp prop.
exact (@aer_separation_minimal R X N0 H0 sigma q mn0 rn0 mh0 rh0 qp tv0
  _ mp rp order).
Qed.
End SeparationPullback.
