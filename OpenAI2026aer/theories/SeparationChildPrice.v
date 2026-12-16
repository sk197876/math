(** OpenAI (2026), Proposition 4.3. The induction
    hypothesis on a translated cell. *)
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
  InwardSignedWeight GaussianKernel GaussianCutoff GaussianProbes SeparationTranslation ContactBorelSource ContactThreshold.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section SeparationChildPrice.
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
Variables (tau : measure) (I : (Z -> R) -> R) (A : (X -> R) -> R).
Local Notation mu := (measure_pushforward j (place tau)).
Local Notation cb := (@metric_closed_ball R V).
Local Notation test := (@aer_inward_signed_weight R V).
Local Notation price := (fun z h e => fine ((a%:E * tau (cb z (4*h)%R))%E)+e*h^+n).
Hypothesis fm : @aer_contact_finite_measure R V mu.
Hypothesis back : forall w : X -> line, continuous w -> (forall y, ~ D y -> w y = 0) ->
  I (fun z => weight w (j z)) = a*A w.

(** Source for [aer_separation_child_charge]: blueprint
    eq:ct:child-contact-bound. The enlarged ball measured
    by the induction hypothesis does not cross the parent
    boundary. *)
Lemma aer_separation_child_charge (z : X) (h e : R) :
  0 < h -> mdist centre z + 20*h <= 4*r ->
  price (z-d)%R h e <= fine (mu (cb z (20*h)))+e*h^+n.
Proof.
move=> hp room.
have inside : mdist centre z + 4*h <= 4*r by lra.
have sub : cb z (4*h) `<=` cb z (20*h).
  by move=> y hz; apply: (le_trans hz); rewrite (ler_pM2r hp) ler_nat.
have compare := @aer_contact_mass_mono R V mu fm _ _ sub.
rewrite (@aer_contact_placed_nested R n x r a tau rp z (4*h) inside).1 in compare.
exact (lerD compare (lexx _)).
Qed.

(** Source for [aer_separation_child_price]: blueprint
    eq:ct:child-contact-bound and eq:ct:node-conclusion.
    Either the induction price or the finer price at the
    bottom may be used. *)
Theorem aer_separation_child_price (y : X) (T s h e p : R) :
  0 < h -> 20*h <= s -> T*s+s <= r -> mdist centre y <= r -> 0 <= p ->
  (forall z, mdist y z <= T*s -> forall w, test (z-d) h w ->
    a*A w <= p*price (z-d)%R h e) ->
  forall z, mdist y z <= T*s -> forall w, test z h w ->
    I (fun u => w (j u)) <= p*(fine (mu (cb z (20*h)))+e*h^+n).
Proof.
move=> hp small guard near pn next z close w wt.
have [_ room inside] := @aer_separation_cell_room R n x r y z T s h
  hp small guard near close.
rewrite (@aer_separation_pull_weight R n x r a I A back z h w hp inside wt).
have shift := @aer_separation_shift_weight R n x r z h w wt.
apply: (le_trans (next z close _ shift)).
exact (ler_wpM2l pn (aer_separation_child_charge e hp room)).
Qed.
End SeparationChildPrice.
