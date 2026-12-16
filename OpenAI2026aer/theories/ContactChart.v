(** OpenAI (2026), proof of Proposition 4.3.
    The measures and signed action of the translated node.
    The mass and the two energy terms have the same normalisation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricSubsetBackground
  CompactMetricSubset CompactMetricFiniteRadon SubtypeCompactHausdorff
  MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP
  MeasureSubsetIntegral MeasureScaleIntegral SummableRealFunctionUP
  MeasureIntegralUniqueness RadonMeasureUP RadonBorelRegularity
  MeasurePushforward ProperMapUP RadonProperPushforward
  RadonWeightedPushforwardIntegral OpenSubspaceMeasure
  SubspaceBorelRegularMeasure RestrictedIntegralIdentity
  PartialZeroExtension MeasureIntegralGraphEquivalence
  FunctionLatticeUP CompactSupportFunctionUP.
From Allard Require Import AllardRadonMeasures AllardWeakTopology
  AllardVarifoldScalings.
From OpenAI2026aer Require Import ContactProbability ContactRadon.

From Federer Require Import MetricClosedBalls EuclideanClosedBallCompact
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  InnerNormedTopology NormMetricScaleContinuity.
From OpenAI2026aer Require Import ContactCell ContactRoom ContactWeight
  ContactTrace ContactPlacement ContactPlacementTests TotalVariation MassVariation
  ContactMassOrder ContactCombination.
From Federer Require Import DaniellIntegralUP MeasureBinaryAddition.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Chart.
Variables (R : realType) (n : nat).
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Variable x : X.
Variable r : R.
Let l := 16*r.
Local Notation D := (@metric_closed_ball R V x (4*r)).
Local Notation S := (@aer_contact_cube R n l).
Local Notation Z := [the metricType R of (@metric_subset R V S)].
Local Notation j := (fun z : Z => (val z : X)).
Local Notation measure := (set X -> \bar R).
Local Notation d := (@aer_contact_displacement R n x r).
Local Notation weight := (@aer_contact_placed_weight R n x r).
Variable a : R.
Local Notation place := (@aer_contact_placed_measure R n x r a).
Variables N H rho P Q F : measure.
Variables q C c : R.
Local Notation tau := (@aer_contact_total R V rho P Q).
Local Notation A := (@aer_contact_combination R V N H P Q F q C c).
Local Notation T := (place tau).
Local Notation S0 := (@aer_contact_combination R Z
  (place N) (place H) (place P) (place Q) (place F) q C c).

Hypotheses (rp : 0 < r) (ap : 0 < a).
Hypotheses (mn : is_measure N) (rn : is_radon_measure N)
  (mh : is_measure H) (rh : is_radon_measure H)
  (mr : is_measure rho) (rr : is_radon_measure rho)
  (mp : is_measure P) (pr : is_radon_measure P)
  (mq : is_measure Q) (rq : is_radon_measure Q)
  (mf : is_measure F) (rf : is_radon_measure F).
Let laws := @aer_contact_placed_laws R n x r a rp ap.

(** Source for [aer_contact_placed_total]: blueprint eq:ct:node-hypotheses.
    Translation preserves the sum, also on arbitrary sets. *)
Lemma aer_contact_placed_total :
    T = @aer_contact_total R Z (place rho) (place P) (place Q).
Proof.
apply: funext=> U; rewrite /T /place /aer_contact_total.
by rewrite (ge0_muleDr _ (adde_ge0 (measure_nonnegative mr _)
  (measure_nonnegative mp _)) (measure_nonnegative mq _))
  (ge0_muleDr _ (measure_nonnegative mr _) (measure_nonnegative mp _)).
Qed.

Hypothesis qp : 0 <= q.
Hypothesis order : @aer_contact_mass_order R V N H rho q.
Let a0 : (0 <= a%:E)%E := (ltac:(by rewrite lee_fin ltW)).
Let q0 : (0 <= q%:E)%E := (ltac:(by rewrite lee_fin)).

(** Source for [aer_contact_placed_mass_order]: blueprint eq:st:variation
    and eq:ct:node-hypotheses. Both signs of the mass error
    obey the bound after the change of coordinates. *)
Theorem aer_contact_placed_mass_order :
    @aer_contact_mass_order R Z (place N) (place H) (place rho) q.
Proof.
move=> U.
pose Y := D `&` ((fun y : X => y+d) @^-1` (j @` U)).
have [up low] := order Y.
have left := lee_wpmul2l a0 up.
have right := lee_wpmul2l a0 low.
rewrite (ge0_muleDr _ (measure_nonnegative mr _)
  (mule_ge0 q0 (measure_nonnegative mh _))) [(a%:E * (q%:E * _))%E]muleCA in left.
rewrite (ge0_muleDr _ (measure_nonnegative mr _) (measure_nonnegative mn _))
  [(a%:E * (q%:E * _))%E]muleCA in right.
exact (conj left right).
Qed.

(** Source for [aer_contact_chart_source]: blueprint eq:ct:node-hypotheses
    and eq:ct:localized-source. The controlling measure is
    the translated restriction of the original total. *)
Theorem aer_contact_chart_source :
    1 <= C -> 0 <= c <= 1 -> (forall U, (F U <= P U)%E) ->
    is_measure T /\ is_radon_measure T /\
    T setT = (a%:E * tau D)%E /\
    is_daniell_integral (@compactly_supported_continuous_functions R Z) S0 /\
    exists variation, aer_total_variation S0 variation /\
      forall U, (variation U <= (C+3)%:E * T U)%E.
Proof.
move=> cp small far.
have [mt [rt mass]] := @laws tau
  (@aer_contact_total_measure R V rho P Q mr mp mq)
  (@aer_contact_total_radon R V rho P Q mr rr mp pr mq rq).
split; first exact mt.
split; first exact rt.
split; first exact mass.
have [m1 [r1 _]] := @laws N mn rn.
have [m2 [r2 _]] := @laws H mh rh.
have [m3 [r3 _]] := @laws rho mr rr.
have [m4 [r4 _]] := @laws P mp pr.
have [m5 [r5 _]] := @laws Q mq rq.
have [m6 [r6 _]] := @laws F mf rf.
rewrite aer_contact_placed_total.
apply: (@aer_contact_combination_variation R Z (place N) (place H)
  (place rho) (place P) (place Q) (place F) q C c
  m1 r1 m2 r2 m3 r3 m4 r4 m5 r5 m6 r6 qp cp small
  aer_contact_placed_mass_order)=> U.
exact (lee_wpmul2l a0 (far _)).
Qed.

(** Source for [aer_contact_chart_weight]: blueprint eq:ct:node-conclusion.
    A supported chart weight and its translate give the
    same signed value up to the chart normalisation. *)
Theorem aer_contact_chart_weight (w : X -> line) :
    continuous w -> (forall y, ~ D y -> w y = 0) ->
    S0 (fun z => weight w (j z)) = a*A w.
Proof.
move=> cw off.
have test mu mm rm := @aer_contact_placed_weight_test R n x r a rp ap
  mu mm rm w cw off.
rewrite /S0 /A /aer_contact_combination (test N mn rn) (test H mh rh)
  (test P mp pr) (test Q mq rq) (test F mf rf).
ring.
Qed.
End Chart.
