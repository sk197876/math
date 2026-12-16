(** OpenAI (2026), proof of Proposition 4.3.
    Integrals on the closed ball and on the cube. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section PlacementTests.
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

Hypotheses (rp : 0 < r) (ap : 0 < a).
Local Notation i := (@aer_contact_placement R n x r rp).
Variable mu : measure.
Hypotheses (mm : is_measure mu) (rm : is_radon_measure mu).

Local Lemma nonempty : exists y, D y.
Proof.
exists x; rewrite /metric_closed_ball /= mdistxx; by move: rp; lra.
Qed.

(** Source for [aer_contact_placed_test]: blueprint eq:ct:stopping-q.
    A continuous test on the chart may be integrated over
    the closed ball even when its support is larger. *)
Theorem aer_contact_placed_test f (g : Z -> line) :
    continuous (f : X -> line) ->
    (forall z : B, g (i z) = f (val z)) ->
    let u := radon_value (measure_restrict mu D) f in
    is_measure_subset_integral mu D (real_total_integrand f) u%:E /\
    radon_value (place mu) g = a*u.
Proof.
move=> cf eq u.
have [first second] := @aer_contact_trace_match R V Z D i a mu
  (@euclidean_closed_metric_ball_compact R n x (4*r)) nonempty ap mm rm f g cf eq.
split=> //; rewrite (@aer_contact_placed_trace R n x r a rp mu).
exact (radon_valueP second).
Qed.

(** Source for [aer_contact_placed_weight_test]: blueprint
    eq:ct:node-conclusion. The value on the original
    measure is recovered for supported tests. *)
Theorem aer_contact_placed_weight_test (w : X -> line) :
    continuous w -> (forall y, ~ D y -> w y = 0) ->
    radon_value (place mu) (fun z => weight w (j z)) = a*radon_value mu w.
Proof.
move=> cw off; rewrite (@aer_contact_placed_trace R n x r a rp mu).
apply: (@aer_contact_trace_supported R V Z D i a mu
  (@euclidean_closed_metric_ball_compact R n x (4*r)) nonempty ap mm rm
  w _ cw _ off)=> z.
by rewrite /weight aer_contact_placement_val addrK.
Qed.

(** Source for [aer_contact_placed_at]: blueprint eq:ct:stopping-q.
    For kernels keep the centre in the original coordinates.
    Simultaneous translation of both arguments cancels. *)
Theorem aer_contact_placed_at y (k : X -> line) :
    continuous k ->
    let f := fun z => k (y-z) in
    let u := radon_value (measure_restrict mu D) f in
    is_measure_subset_integral mu D (real_total_integrand f) u%:E /\
    radon_value (place mu) (fun z => k (y+d-j z)) = a*u.
Proof.
move=> ck f u.
have sub : continuous (fun z : X => y-z).
  move=> z; exact (@continuousB R X X (fun _ => y) id z
    (@cst_continuous X X y z) (@cvg_id X (nbhs z))).
have cf : continuous f.
  move=> z; exact (@continuous_comp X X line _ _ z (sub z) (ck _)).
apply: (@aer_contact_placed_test f _ cf)=> z.
by rewrite aer_contact_placement_val opprD addrACA subrr addr0.
Qed.
End PlacementTests.
