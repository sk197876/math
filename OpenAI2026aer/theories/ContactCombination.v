(** OpenAI (2026), proof of Proposition 4.3.
    The signed measure and its controlling measure on a node. *)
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
  ContactDomination ContactSignedBound ContactMassOrder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Combination.
Variables (R : realType) (X : metricType R).
Local Notation measure := (set X -> \bar R).
Local Notation value := (@radon_value R X).
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation pos := (positive_function_lattice K).
Variables N H rho P Q F : measure.
Variables q C c : R.

(** Source for [aer_contact_total]: blueprint eq:ct:node-hypotheses.
    P is the tilt measure, Q is the reference term. *)
Definition aer_contact_total (S : set X) := (rho S + P S + Q S)%E.

(** Source for [aer_contact_combination]: blueprint eq:ct:node-hypotheses.
    F is the far part of P. The scalar q counts the sheets. *)
Definition aer_contact_combination (f : X -> R) :=
  2*(value N f - q * value H f) - value P f - C*value Q f + c*value F f.

Local Notation tau := aer_contact_total.
Local Notation A := aer_contact_combination.
Hypotheses (mn : is_measure N) (rn : is_radon_measure N)
  (mh : is_measure H) (rh : is_radon_measure H)
  (mr : is_measure rho) (rr : is_radon_measure rho)
  (mp : is_measure P) (rp : is_radon_measure P)
  (mq : is_measure Q) (rq : is_radon_measure Q)
  (mf : is_measure F) (rf : is_radon_measure F).

(** Source for [aer_contact_total_measure]: blueprint eq:ct:node-hypotheses. *)
Lemma aer_contact_total_measure : is_measure tau.
Proof.
exact (measure_binary_addition_is_measure (measure_binary_addition_is_measure mr mp) mq).
Qed.

(** Source for [aer_contact_total_radon]: blueprint eq:ct:node-hypotheses. *)
Lemma aer_contact_total_radon : is_radon_measure tau.
Proof.
exact (radon_measure_binary_addition (measure_binary_addition_is_measure mr mp)
  mq (radon_measure_binary_addition mr mp rr rp) rq).
Qed.

(** Source for [aer_contact_total_test]: blueprint eq:ct:node-hypotheses.
    All three terms use the same test and scale. *)
Lemma aer_contact_total_test f : pos f ->
    value tau f = value rho f + value P f + value Q f.
Proof.
move=> pf.
have mt := measure_binary_addition_is_measure mr mp.
have rt := radon_measure_binary_addition mr mp rr rp.
rewrite /tau (@aer_contact_test_sum R X _ _ mt rt mq rq f pf).
by rewrite (@aer_contact_test_sum R X _ _ mr rr mp rp f pf).
Qed.

Local Lemma linear : is_linear_functional_on_functions K A.
Proof.
split.
- move=> f g kf kg; rewrite /A
    (radon_value_add mn rn kf kg) (radon_value_add mh rh kf kg)
    (radon_value_add mp rp kf kg) (radon_value_add mq rq kf kg)
    (radon_value_add mf rf kf kg); ring.
move=> a f kf; rewrite /A
  (@radon_value_scale R X N a f mn rn kf) (@radon_value_scale R X H a f mh rh kf)
  (@radon_value_scale R X P a f mp rp kf) (@radon_value_scale R X Q a f mq rq kf)
  (@radon_value_scale R X F a f mf rf kf); ring.
Qed.

Hypotheses (qp : 0 <= q) (large : 1 <= C) (small : 0 <= c <= 1).
Hypothesis mass : @aer_contact_mass_order R X N H rho q.
Hypothesis far : forall S, (F S <= P S)%E.

(** Source for [aer_contact_combination_bound]: blueprint
    eq:ct:node-hypotheses. The coefficient C+3 is independent
    of the mass error and the far penalty. *)
Lemma aer_contact_combination_bound f : pos f ->
    `|A f| <= (C+3)*value tau f.
Proof.
move=> pf.
have defect := (@aer_contact_mass_order_tests R X N H rho q
  mn rn mh rh qp mr rr).2 mass f pf.
have bound := @aer_contact_test_order R X F P mf rf mp rp far f pf.
have d := radon_value_nonnegative mr rr pf.1 pf.2.
have p := radon_value_nonnegative mp rp pf.1 pf.2.
have u := radon_value_nonnegative mq rq pf.1 pf.2.
have v := radon_value_nonnegative mf rf pf.1 pf.2.
have c1 := large.
have /andP[lo hi] := small.
have lo' := mulr_ge0 lo v.
have hi' := ler_wpM2r v hi.
have c1p : 0 <= C by lra.
have hd := mulr_ge0 c1p d.
have hp := mulr_ge0 c1p p.
have hu := mulr_ge0 c1p u.
rewrite /A (aer_contact_total_test pf) ler_norml.
move: defect; rewrite ler_norml=> /andP[lower upper].
by apply/andP; split; nra.
Qed.

(** Source for [aer_contact_combination_variation]: blueprint
    eq:ct:localized-source and eq:ct:node-hypotheses.
    The domination is on arbitrary sets, including the whole
    closed cube of representatives. *)
Theorem aer_contact_combination_variation :
    is_daniell_integral K A /\
    exists variation, aer_total_variation A variation /\
      forall S, (variation S <= (C+3)%:E * tau S)%E.
Proof.
have pos' : 0 < C+3 by move: large; lra.
split.
- exact (@aer_contact_source_daniell R X A tau (C+3)
    aer_contact_total_measure aer_contact_total_radon pos' linear
    aer_contact_combination_bound).
exact (@aer_contact_source_variation R X A tau (C+3)
  aer_contact_total_measure aer_contact_total_radon pos' linear
  aer_contact_combination_bound).
Qed.
End Combination.
