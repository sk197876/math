(** OpenAI (2026), Proposition 4.3. Variation under a
    homeomorphism of the parameter space. *)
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
From OpenAI2026aer Require Import SeparationMinimal SeparationPullback.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section SeparationIsomorphism.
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

Variables (F G : X -> X).
Hypotheses (cf : continuous F) (cg : continuous G)
  (fg : cancel F G) (gf : cancel G F).

(** Source for [aer_separation_inverse_image]: blueprint
    eq:st:scaling. This identity holds on arbitrary sets. *)
Lemma aer_separation_inverse_image (B : set X) :
  G @^-1` B = F @` B.
Proof.
apply/seteqP; split.
- move=> y by0; exists (G y)=> //; exact (gf y).
by move=> _ [y by0 <-]; rewrite /preimage /= fg.
Qed.

(** Source for [aer_separation_variation_image]: blueprint
    eq:st:variation and eq:st:scaling. Apply the minimality
    of the variation in both directions. *)
Theorem aer_separation_variation_image :
  (forall B, N0 B = N (G @^-1` B)) -> (forall B, H0 B = H (G @^-1` B)) ->
  forall B, sigma B = rho (F @` B).
Proof.
move=> ni hi B.
have pg : is_proper_map G.
  by move=> K0 ck; rewrite aer_separation_inverse_image;
    exact (continuous_compact (continuous_subspaceT cf) ck).
have pf : is_proper_map F.
  move=> K0 ck; have eqn : F @^-1` K0 = G @` K0.
    apply/seteqP; split.
    - move=> y ky; exists (F y)=> //; exact (fg y).
    by move=> _ [y ky <-]; rewrite /preimage /= gf.
  by rewrite eqn; exact (continuous_compact (continuous_subspaceT cg) ck).
have pre Z : G @^-1` (F @^-1` Z) = Z.
  by apply: funext=> y; rewrite /preimage /= gf.
have pre' Z : F @^-1` (G @^-1` Z) = Z.
  by apply: funext=> y; rewrite /preimage /= fg.
have n Z : N Z = N0 (F @^-1` Z) by rewrite ni pre.
have h Z : H Z = H0 (F @^-1` Z) by rewrite hi pre.
have first := @aer_separation_push_variation R X N H rho q mn rn mh rh qp tv
  N0 H0 sigma mn0 rn0 mh0 rh0 tv0 G cg pg ni hi B.
have second := @aer_separation_push_variation R X N0 H0 sigma q mn0 rn0 mh0 rh0 qp tv0
  N H rho mn rn mh rh tv F cf pf n h (G @^-1` B).
by rewrite pre' in second; rewrite -aer_separation_inverse_image; exact (le_anti (introT andP (conj first second))).
Qed.
End SeparationIsomorphism.
