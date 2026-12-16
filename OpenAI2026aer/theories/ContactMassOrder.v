(** OpenAI (2026), proof of Proposition 4.3.
    Transport the domination of the mass error through
    restriction and change of coordinates. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section MassOrder.
Variables (R : realType) (X : metricType R).
Local Notation measure := (set X -> \bar R).
Local Notation value := (@radon_value R X).
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation pos := (positive_function_lattice K).

(** Source for [aer_contact_sum_order]: blueprint eq:st:variation.
    Compare one measure with the sum of two others. *)
Lemma aer_contact_sum_order (mu nu rho : measure) :
    is_measure mu -> is_radon_measure mu ->
    is_measure nu -> is_radon_measure nu ->
    is_measure rho -> is_radon_measure rho ->
    (forall f, pos f -> value mu f <= value rho f + value nu f) <->
    (forall S, (mu S <= rho S + nu S)%E).
Proof.
move=> mm rm mn rn mr rr.
pose total := fun S => (rho S + nu S)%E.
have mt := measure_binary_addition_is_measure mr mn.
have rt := radon_measure_binary_addition mr mn rr rn.
split.
- move=> le S; rewrite -[leRHS]mul1e.
  apply: (@aer_contact_set_order R X mu total mm rm mt rt 1 ltr01 _ S)=> f pf.
  rewrite mul1r (@aer_contact_test_sum R X rho nu mr rr mn rn f pf).
  exact (le f pf).
move=> le f pf.
rewrite -(@aer_contact_test_sum R X rho nu mr rr mn rn f pf).
exact (@aer_contact_test_order R X mu total mm rm mt rt le f pf).
Qed.

Variables N H rho : measure.
Variable q : R.

(** Source for [aer_contact_mass_order]: blueprint eq:st:variation
    and eq:ct:node-hypotheses. Both inequalities concern
    positive measures and therefore pass to restrictions. *)
Definition aer_contact_mass_order :=
  forall S, (N S <= rho S + q%:E * H S)%E /\
    (q%:E * H S <= rho S + N S)%E.

Hypotheses (mn : is_measure N) (rn : is_radon_measure N)
  (mh : is_measure H) (rh : is_radon_measure H) (qp : 0 <= q).

(** Source for [aer_contact_mass_order_tests]: blueprint
    eq:ct:node-hypotheses. The test form and the set form
    are equivalent for arbitrary positive Radon measures. *)
Theorem aer_contact_mass_order_tests :
    is_measure rho -> is_radon_measure rho ->
    (forall f, pos f ->
      `|value N f - q * value H f| <= value rho f) <->
    aer_contact_mass_order.
Proof.
move=> mr rr.
case: (eqVneq q 0)=> eq.
- split.
  + move=> cmp S; rewrite eq mul0e adde0.
    split; last exact (adde_ge0 (measure_nonnegative mr S) (measure_nonnegative mn S)).
    rewrite -[leRHS]mul1e.
    apply: (@aer_contact_set_order R X N rho mn rn mr rr 1 ltr01 _ S)=> f pf.
    have hi := cmp f pf; rewrite eq mul0r subr0 in hi.
    by rewrite mul1r; exact (le_trans (ler_norm _) hi).
  + move=> cmp f pf.
    have le S : (N S <= rho S)%E.
      by have := (cmp S).1; rewrite eq mul0e adde0.
    rewrite eq mul0r subr0 (ger0_norm (radon_value_nonnegative mn rn pf.1 pf.2)).
    exact (@aer_contact_test_order R X N rho mn rn mr rr le f pf).
have qp' : 0 < q by rewrite lt_neqAle eq_sym eq qp.
pose M := measure_scale q H.
have mm := measure_scale_is_measure mh qp'.
have rm := measure_scale_radon mh rh qp'.
have first := @aer_contact_sum_order N M rho mn rn mm rm mr rr.
have second := @aer_contact_sum_order M N rho mm rm mn rn mr rr.
have eval f (kf : K f) := @aer_contact_test_scale R X H mh rh q f qp' kf.
split.
- move=> cmp S; split.
  + apply: (first.1 _ S)=> f pf.
    rewrite /M (eval f pf.1); by have := cmp f pf; rewrite ler_norml=> /andP[_ hi]; lra.
  + apply: (second.1 _ S)=> f pf.
    rewrite /M (eval f pf.1); by have := cmp f pf; rewrite ler_norml=> /andP[lo _]; lra.
move=> cmp f pf.
have le := first.2 (fun S => (cmp S).1) f pf.
have ge := second.2 (fun S => (cmp S).2) f pf.
rewrite /M (eval f pf.1) in le ge.
by rewrite ler_norml; apply/andP; split; lra.
Qed.

(** Source for [aer_contact_mass_variation_order]: blueprint eq:st:ML
    and eq:st:variation. Apply the supremum defining the
    variation to each positive test itself. *)
Theorem aer_contact_mass_variation_order :
    aer_total_variation (aer_mass_action mn rn mh rh q) rho ->
    aer_contact_mass_order.
Proof.
move=> tv.
apply: (aer_contact_mass_order_tests (aer_total_measure tv)
  (aer_total_radon tv)).1=> f pf.
have [a [int sup]] := aer_total_supremum tv pf.
have eq := @aer_mass_action_value R X N H mn rn mh rh q f _ _ pf.1
  (radon_value_integral mn rn pf.1) (radon_value_integral mh rh pf.1).
rewrite -eq (radon_valueP int) -lee_fin.
apply: (extended_real_supremum_upper sup).
exists f; split=> //; split; first exact pf.1.
by move=> x; rewrite (ger0_norm (pf.2 x)).
Qed.
End MassOrder.
