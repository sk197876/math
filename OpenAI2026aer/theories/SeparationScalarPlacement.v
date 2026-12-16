(** OpenAI (2026), Proposition 4.3. The scalar
    estimate on the representatives of a cell. *)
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
  ContactTrace ContactPlacement.

From OpenAI2026aer Require Import ContactPlacementTests ContactChartBalls
  InwardSignedWeight GaussianKernel GaussianCutoff GaussianProbes ContactCombination SeparationTranslation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section SeparationScalarPlacement.
Variables (R : realType) (n : nat).
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Variable x : X.
Variable r : R.
Let l := 16*r.
Local Notation D := (@metric_closed_ball R V x (4*r)).
Local Notation B := [the metricType R of (@metric_subset R V D)].
Local Notation S := (@aer_contact_cube R n l).
Local Notation Z := [the metricType R of (@metric_subset R V S)].
Local Notation j := (fun z : Z => (val z : X)).
Local Notation centre := (@aer_contact_midpoint R n l).
Local Notation measure := (set X -> \bar R).
Local Notation compact_measure := (set Z -> \bar R).
Local Notation d := (@aer_contact_displacement R n x r).
Local Notation weight := (@aer_contact_placed_weight R n x r).
Variable a : R.
Local Notation place := (@aer_contact_placed_measure R n x r a).

Hypothesis rp : 0 < r.
Variables (rho P Q : measure).
Hypotheses (mp : is_measure P) (mq : is_measure Q).
Local Notation tau := (@aer_contact_total R V rho P Q).
Local Notation mu := (measure_pushforward j (place tau)).
Local Notation energy := (fun A => (P A+Q A)%E).
Local Notation en := (measure_pushforward j
  (fun A => (place P A+place Q A)%E)).
Local Notation cb := (@metric_closed_ball R V).

(** Source for [aer_separation_placed_energy]: blueprint
    eq:ct:nearhit-scalar. The two positive measures have
    a common factor on every cell inside the node. *)
Lemma aer_separation_placed_energy (z : X) (h : R) :
  mdist centre z + h <= 4*r ->
  en (cb z h) = (a%:E * energy (cb (z-d)%R h))%E.
Proof.
move=> room.
change ((measure_pushforward j (place P) (cb z h)+
    measure_pushforward j (place Q) (cb z h))%E = (a%:E * energy (cb (z-d)%R h))%E).
by rewrite (@aer_contact_placed_nested R n x r a P rp z h room).1
  (@aer_contact_placed_nested R n x r a Q rp z h room).1
  (ge0_muleDr _ (measure_nonnegative mp _) (measure_nonnegative mq _)).
Qed.

(** Source for [aer_separation_scalar_placement]: blueprint
    eq:ct:nearhit-scalar. The enlarged ball remains in the
    parent. The mass hypothesis and the estimate on the
    smaller ball therefore use unrestricted measures. *)
Theorem aer_separation_scalar_placement (y z : X) (T s h K U : R) :
  0 < h -> 20*h <= s -> T*s+s <= r ->
  mdist centre y <= r -> mdist y z <= T*s ->
  (mu (cb z (20*h)%R) <= U%:E)%E ->
  (forall p, mdist x p <= 2*r ->
    (a%:E * tau (cb p (20*h)%R) <= U%:E)%E ->
    (a%:E * tau (cb p h) <= K%:E * (a%:E * energy (cb p (20*h)%R)))%E) ->
  (mu (cb z h) <= K%:E * en (cb z (20*h)%R))%E.
Proof.
move=> hp small guard near close mass estimate.
have [here room _] := @aer_separation_cell_room R n x r y z T s h
  hp small guard near close.
have inside : mdist centre z+h <= 4*r by lra.
rewrite (@aer_contact_placed_nested R n x r a tau rp z (20*h)%R room).1 in mass.
rewrite (@aer_contact_placed_nested R n x r a tau rp z h inside).1
  (aer_separation_placed_energy room).
exact (estimate _ here mass).
Qed.
End SeparationScalarPlacement.
