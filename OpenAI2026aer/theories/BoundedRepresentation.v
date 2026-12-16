(** OpenAI (2026), Lemma 2.5. Signed Radon representation
    of a uniformly bounded linear functional. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  SummableRealFunctionUP FiniteSignedRealIntegral MeasureIntegralUniqueness
  RealIntegralFunctionalUP RealIntegralFunctional RadonCompactScalarIntegral
  FunctionLatticeUP CompactSupportFunctionUP CompactSupportFunctionLattice
  VectorFunctionLattice CompactUniformNorm DaniellIntegralUP DaniellVariationUP
  DaniellVariation DaniellVariationFunctionals CompactDaniellTotalVariation
  CompactSupportRadonRepresentation VectorVariationSupremum ExtendedRealBoundsUP
  CompactOpenContentUP RadonPositiveCompactOpenContent RadonPositiveCompactUniqueness.
From Federer Require Import CompactSupportRieszRepresentation
  FunctionLatticeSeminormUP MonotoneDaniellIntegralUP DaniellIntegralNegation
  DaniellIntegralAlgebra DaniellSpaceCompactness.
From Federer Require Import CompactPositiveConeExtension PositiveDifferenceFunctional
  DaniellVariationBounds RadonBorelRegularity UniformFunctionNormUP UniformFunctionNorm
  CompactFunctionSpaceUP CompactFunctionSpace CompactFunctionSpaceLaws
  PartialLinearMap HahnBanach.
From OpenAI2026aer Require Import BoundedVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundedRepresentation.
Variables (R : realType) (X : topologicalType).
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation pos := (positive_function_lattice K).
Local Notation int mu f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Variable A : (X -> R) -> R.
Variable E : R.
Hypotheses (hx : hausdorff_space X) (lx : locally_compact (@setT X)).
Local Notation lat := (@compactly_supported_continuous_functions_lattice R X).

(** Source for [aer_variation_difference]: blueprint lt:scalar
    and Federer (1969), 2.5.5, p. 96. Extend the identity for
    positive tests by subtracting the two parts of a signed test. *)
Lemma aer_variation_difference (P Q : (X -> R) -> R) :
  is_daniell_integral K A ->
  is_daniell_positive_variation K A P -> is_daniell_negative_variation K A Q ->
  forall f, K f ->
    A f = positive_difference_functional P f - positive_difference_functional Q f.
Proof.
move=> da hp hn f kf.
have [pf nf] := positive_parts_membership lat kf.
have one := daniell_positive_negative_identity lat da hp hn pf.
have two := daniell_positive_negative_identity lat da hp hn nf.
have neg := compactly_supported_opp nf.1.
rewrite -{1}(positive_parts_difference f) (daniell_integral_add da pf.1 neg)
  (daniell_compact_support_opp da nf.1) one two /positive_difference_functional.
by ring.
Qed.

(** Source for [aer_bounded_representation]: blueprint lt:scalar,
    eq:lt:gradient-equation and Federer (1969), 2.5.13–14,
    pp. 106–108. Each of the two measures has mass at most E. *)
Theorem aer_bounded_representation :
  is_linear_functional_on_functions K A ->
  (forall (f : X -> R) (s : R), K f -> 0 <= s ->
    (forall x, `|f x| <= s) -> `|A f| <= E*s) ->
  exists mu nu : set X -> \bar R,
    [ /\ is_measure mu /\ is_radon_measure mu, is_measure nu /\ is_radon_measure nu,
      (mu setT <= E%:E)%E, (nu setT <= E%:E)%E &
      forall f, K f -> exists p q : R, [ /\ int mu f p, int nu f q & A f = p-q ] ].
Proof.
move=> lin bound.
have da := @aer_bounded_daniell R X A E hx lx lin
  (fun f s kf sn le => le_trans (ler_norm _) (bound f s kf sn le)).
have hp := daniell_positive_variation_specification lat da.
have hn := daniell_negative_variation_specification lat da.
have unit f (kf : K f) (le : forall x, `|f x| <= 1) : `|A f| <= E.
  by have h := bound f 1 kf ler01 le; rewrite mulr1 in h.
have [mu [mm rm bm im]] := @aer_positive_representation R X A E hx lx _ da hp
  (fun f kf le => le_trans (ler_norm _) (unit f kf le)).
have neg f (kf : K f) (le : forall x, `|f x| <= 1) : - A f <= E.
  by apply: (le_trans (ler_norm _)); rewrite normrN; exact (unit f kf le).
have [nu [mn rn bn jn]] := @aer_positive_representation R X _ E hx lx _
  (daniell_integral_negate lat da) hn neg.
exists mu,nu; split=> // f kf.
eexists; eexists; split; first exact (im f kf).
- exact (jn f kf).
exact (aer_variation_difference da hp hn kf).
Qed.
End BoundedRepresentation.
