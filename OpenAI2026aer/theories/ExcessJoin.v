(** OpenAI (2026), Lemma 5.1. Joining estimates on two Borel sets. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MeasureUP MeasureBasic
  RadonMeasureUP MeasureIntegralUP SummableRealFunctionUP
  MeasureIntegralUniqueness RadonCompactScalarIntegral FunctionLatticeUP
  CompactSupportFunctionUP CompactSupportFunctionLattice VectorVariationSupremum
  ExtendedRealBoundsUP MonotoneDaniellIntegralUP
  ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic
  TopologicalBorel BorelFamilyBasic BorelRegularMeasureUP RadonBorelRegularity
  MeasureIntegralGraphEquivalence FiniteDominatedNonnegativeIntegral
  RadonPositiveCompactComparison SubgraphRadonMeasureSum
  VariationMeasureIntegral MeasureBinaryAddition MeasureScaleIntegral
  VectorFunctionLattice CompactSupportRieszRepresentation
  FunctionLatticeSeminormUP DaniellIntegralUP CompactDaniellTotalVariation
  CompactUniformNorm DaniellIntegralNegation DaniellIntegralAlgebra.
From Allard Require Import AllardRadonMeasures AllardWeakTopology
  AllardVarifoldScalings.
From OpenAI2026aer Require Import TotalVariation MassVariation
  ContactDomination ContactSignedBound ContactMassOrder ContactCombination.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section ExcessJoin.
Variables (R : realType) (X : metricType R).
Local Notation measure := (set X -> \bar R).
Local Notation value := (@radon_value R X).
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation pos := (positive_function_lattice K).
Variables M H P : measure.
Hypotheses (mm : is_measure M) (rm : is_radon_measure M)
  (mh : is_measure H) (rh : is_radon_measure H)
  (mp : is_measure P) (rp : is_radon_measure P).
Variable E : set X.
Hypotheses (be : borel_set E)
  (off : forall A, borel_set A -> A `<=` ~` E -> (M A <= H A)%E)
  (bad : forall A, A `<=` E -> (M A <= H A + P A)%E).

(** Source for [aer_excess_join]: blueprint ex:bottom.
    The extra cost is paid only on E. The common Borel
    test enlargement is taken for the sum on the right. *)
Lemma aer_excess_join A : (M A <= H A + P A)%E.
Proof.
pose G := fun B => (H B + P B)%E.
have mg := measure_binary_addition_is_measure mh mp.
have rg := radon_measure_binary_addition mh mp rh rp.
have [B [sub [bb eqn]]] := borel_regular_cover (radon_borel_regular mg rg) A.
rewrite eqn; apply: (le_trans (measure_mono mm sub)).
have mb := borel_regular_borel_measurable mm (radon_borel_regular mm rm) be.
have hb := borel_regular_borel_measurable mh (radon_borel_regular mh rh) be.
have le := @bad _ (@subIsetr X B E).
have hi := @off _ (borel_family_difference (borel_sets_family X) bb be)
  (fun x bx => bx.2).
have bound := le_trans le (leeD (lexx _) (measure_mono mp (@subIsetl X B E))).
rewrite (mb B) (hb B) [(_ + _ + P B)%E]addeAC.
exact (leeD bound hi).
Qed.

(** Source for [aer_excess_join_test]: blueprint ex:bottom,
    eq:ex:bottom-density. Pass from sets to nonnegative
    continuous tests with compact support. *)
Lemma aer_excess_join_test f : pos f ->
    value M f <= value H f + value P f.
Proof.
exact ((@aer_contact_sum_order R X M P H mm rm mp rp mh rh).2 aer_excess_join f).
Qed.

End ExcessJoin.

Section ExcessSplitOrder.
Variables (R : realType) (X : metricType R).
Local Notation measure := (set X -> \bar R).
Variables N H rho P Q : measure.
Variables q C h : R.
Local Notation tau := (@aer_contact_total R X rho P Q).
Hypotheses (mh : is_measure H) (mr : is_measure rho)
  (mp : is_measure P) (mq : is_measure Q)
  (order : @aer_contact_mass_order R X N H rho q).

(** Source for [aer_excess_order_bad]: blueprint ex:bottom.
    The variation bound alone pays for the exceptional
    part, including any deficient projection rank. *)
Theorem aer_excess_order_bad A :
    0 <= q -> 0 <= C -> 0 <= h ->
    ((2:R)%:E * N A <= (2*q)%:E * H A + (1+h)%:E * P A +
      C%:E * Q A + (2:R)%:E * tau A)%E.
Proof.
move=> qn cn hn.
have two : (0 <= (2:R)%:E)%E by rewrite lee_fin ler0n.
have q0 : (0 <= q%:E)%E by rewrite lee_fin.
have c0 : (0 <= C%:E)%E by rewrite lee_fin.
have h0 : (0 <= (1+h)%:E)%E by rewrite lee_fin addr_ge0 ?ler01.
have le := lee_wpmul2l two (order A).1.
rewrite (ge0_muleDr _ (measure_nonnegative mr _)
  (mule_ge0 q0 (measure_nonnegative mh _))) muleA -EFinM addeC in le.
have left := leeD (leeD (lexx ((2*q)%:E * H A)%E)
  (mule_ge0 h0 (measure_nonnegative mp A))) (mule_ge0 c0 (measure_nonnegative mq A)).
rewrite !adde0 in left.
have right := leeD (leeD (lexx (rho A)) (measure_nonnegative mp A)) (measure_nonnegative mq A).
rewrite !adde0 in right.
exact (le_trans le (leeD left (lee_wpmul2l two right))).
Qed.
End ExcessSplitOrder.
