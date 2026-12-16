(** OpenAI (2026), Lemma 5.1. Cost of an extra projected sheet. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section ExcessCharge.
Variable R : realType.

Local Lemma scalar (n h r p u a K q : R) :
    0 <= r -> 0 <= p -> 0 <= u -> 0 <= a <= 1 -> a*K <= 1 ->
    (q+1)*h <= n+K*(p+u) -> n <= r+q*h ->
    a*h <= r+p+u.
Proof.
move=> rn pn un /andP[an ah] small count order.
have bound : h <= r+K*(p+u) by lra.
have first := ler_wpM2r rn ah.
have second := ler_wpM2r (addr_ge0 pn un) small.
have use := ler_wpM2l an bound.
by lra.
Qed.

Variable X : metricType R.
Local Notation measure := (set X -> \bar R).
Variables (N H rho P Q : measure) (q : nat) (a K : R).
Local Notation tau := (@aer_contact_total R X rho P Q).
Variable D : set X.
Hypotheses (mn : is_measure N) (rn : is_radon_measure N)
  (mh : is_measure H) (rh : is_radon_measure H)
  (mr : is_measure rho) (rr : is_radon_measure rho)
  (mp : is_measure P) (rp : is_radon_measure P)
  (mq : is_measure Q) (rq : is_radon_measure Q)
  (order : @aer_contact_mass_order R X N H rho q%:R)
  (cd : compact D).

Local Lemma finite (mu : measure) B :
    is_measure mu -> is_radon_measure mu -> B `<=` D ->
    exists u : R, 0 <= u /\ mu B = u%:E.
Proof.
move=> mm rm bd.
have nn := measure_nonnegative mm B.
have cap := le_lt_trans (measure_mono mm bd) (radon_compact_finite rm cd).
have fin : mu B \is a fin_num by rewrite (ge0_fin_numE nn).
exists (fine (mu B)); split.
- by rewrite -lee_fin (fineK fin).
by rewrite (fineK fin).
Qed.

(** Source for [aer_excess_count_charge]: blueprint ex:bottom.
    Use the variation of the signed mass to bound the
    discrepancy between the count and q. *)
Lemma aer_excess_count_charge (B : set X) :
    B `<=` D -> 0 <= a <= 1 -> a*K <= 1 ->
    (q.+1%:R%:E*H B <= N B + K%:E*(P B+Q B))%E ->
    (a%:E*H B <= tau B)%E.
Proof.
move=> bd an small high.
have ord := (order B).1.
have [r [r0 er]] := finite mr rr bd.
have [n [n0 en]] := finite mn rn bd.
have [h [h0 eh]] := finite mh rh bd.
have [p [p0 ep]] := finite mp rp bd.
have [u [u0 eu]] := finite mq rq bd.
rewrite er en eh -EFinM -EFinD lee_fin in ord.
rewrite en eh ep eu -?EFinD -?EFinM -?EFinD lee_fin -[q.+1%:R]natr1 in high.
rewrite /tau /aer_contact_total eh er ep eu -?EFinD -?EFinM lee_fin.
exact (scalar r0 p0 u0 an small high ord).
Qed.

(** Source for [aer_excess_charge]: blueprint ex:bottom.
    Both types of exception are paid for by the same
    total charge. Every subset inherits the estimate. *)
Theorem aer_excess_charge (S T : set X) :
    borel_set S -> S `<=` D -> borel_set T ->
    0 <= a <= 1 -> a*K <= 1 ->
    (forall B, borel_set B -> B `<=` S ->
      (q.+1%:R%:E * H B <= N B + K%:E*(P B+Q B))%E) ->
    aer_excess_exceptional H P a T ->
    forall B, B `<=` S `|` T -> (a%:E*H B <= tau B)%E.
Proof.
move=> bs sd bt an small high tilt.
have mt := @aer_contact_total_measure R X rho P Q mr mp mq.
have rt := @aer_contact_total_radon R X rho P Q mr rr mp rp mq rq.
have first : aer_excess_exceptional H tau a S.
  by move=> B bb sub; apply: (aer_excess_count_charge (subset_trans sub sd) an small (high _ bb sub)).
have next : aer_excess_exceptional H tau a T.
  move=> B bb sub; apply: (le_trans (tilt _ bb sub)).
  have le := leeD (leeD (measure_nonnegative mr B) (lexx (P B))) (measure_nonnegative mq B).
  by rewrite add0e adde0 in le.
have bh := radon_borel_regular mh rh.
have bu := radon_borel_regular mt rt.
have [bx exc] := aer_excess_exceptional_union mh bh mt bu bs bt first next.
exact (aer_excess_exceptional_subsets mh bh mt bu bx exc).
Qed.
End ExcessCharge.
