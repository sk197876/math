(** OpenAI (2026), proof of Proposition 4.3.
    Translate the closed fourfold enlargement into the
    fundamental cube with its centre at the midpoint. *)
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
  ContactTrace.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Placement.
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

(** Source for [aer_contact_displacement]: blueprint eq:ct:stopping-q.
    The translation has no scale factor. *)
Definition aer_contact_displacement := centre - x.
Local Notation d := aer_contact_displacement.

(** Source for [aer_contact_displacement_centre]: blueprint eq:ct:stopping-q. *)
Lemma aer_contact_displacement_centre : x+d = centre.
Proof. by rewrite addrC /d subrK. Qed.

(** Source for [aer_contact_shift_distance]: blueprint eq:ct:stopping-q. *)
Lemma aer_contact_shift_distance (y z u : X) :
    mdist (y+u) (z+u) = mdist y z.
Proof. by rewrite !inner_metric_distanceE opprD addrACA subrr addr0. Qed.

(** Source for [aer_contact_shift_continuous]: blueprint eq:ct:stopping-q. *)
Lemma aer_contact_shift_continuous u : continuous (fun y : X => y+u).
Proof.
apply: (@metric_fixed_lipschitz_continuous R V V _ 1 ler01)=> y z.
by rewrite aer_contact_shift_distance mul1r.
Qed.

(** Source for [aer_contact_placed_weight]: blueprint eq:ct:stopping-q.
    The weight is pulled back by translation in the
    opposite direction. *)
Definition aer_contact_placed_weight (w : X -> line) y := w (y-d).

(** Source for [aer_contact_placed_weight_bounds]: blueprint
    eq:ct:node-hypotheses. Translation preserves the range,
    Lipschitz bound and support condition. *)
Theorem aer_contact_placed_weight_bounds (w : X -> line) :
    (forall y, 0 <= w y <= 1) ->
    (forall y z, `|w z-w y| <= mdist y z / r) ->
    (forall y, r < mdist x y -> w y = 0) ->
    let v := aer_contact_placed_weight w in
    (forall y, 0 <= v y <= 1) /\
    (forall y z, `|v z-v y| <= mdist y z / r) /\
    (forall y, r < mdist centre y -> v y = 0).
Proof.
move=> values lip off v; split; first by move=> y; exact (values (y-d)).
split.
- move=> y z; have := lip (y-d) (z-d).
  by rewrite aer_contact_shift_distance.
move=> y far; apply: off.
by rewrite -(@aer_contact_shift_distance x (y-d) d)
  aer_contact_displacement_centre subrK.
Qed.

Variable a : R.

(** Source for [aer_contact_placed_measure]: blueprint eq:ct:node-hypotheses.
    A measure on the actual compact set of representatives.
    The factor a allows a common normalisation of the chart. *)
Definition aer_contact_placed_measure (mu : measure) : compact_measure :=
  fun U => (a%:E * mu (D `&` ((fun y : X => (y+d)%R) @^-1` (j @` U))))%E.
Local Notation place := aer_contact_placed_measure.

Hypothesis rp : 0 < r.
Local Lemma inside y : D y -> S (y+d).
Proof.
move=> near i.
have size : 8*r < l by move: rp; rewrite /l; lra.
have ball : mdist centre (y+d) <= 4*r.
  by rewrite -aer_contact_displacement_centre aer_contact_shift_distance.
have /andP[lo hi] := @aer_contact_midpoint_room R n l r size (y+d) ball i.
by rewrite (ltW lo) (ltW hi).
Qed.

(** Source for [aer_contact_placement]: blueprint eq:ct:stopping-q.
    Regard the translation as a map between compact sets. *)
Definition aer_contact_placement (z : B) : Z :=
  Sub (val z+d) (mem_set (inside (set_valP z))).

(** Source for [aer_contact_placement_val]: blueprint eq:ct:stopping-q. *)
Lemma aer_contact_placement_val z : j (aer_contact_placement z) = val z+d.
Proof. by rewrite /aer_contact_placement SubK. Qed.

(** Source for [aer_contact_placement_continuous]: blueprint eq:ct:stopping-q. *)
Lemma aer_contact_placement_continuous : continuous aer_contact_placement.
Proof.
apply: (@metric_fixed_lipschitz_continuous R B Z _ 1 ler01)=> y z.
by rewrite !metric_subset_distanceE !aer_contact_placement_val
  aer_contact_shift_distance mul1r.
Qed.

(** Source for [aer_contact_placed_trace]: blueprint eq:ct:node-hypotheses.
    The trace and the explicit preimage formula agree even
    on sets which have not been assumed measurable. *)
Lemma aer_contact_placed_trace mu : place mu =
    @aer_contact_trace R V Z D aer_contact_placement a mu.
Proof.
apply: funext=> U; rewrite /place /aer_contact_trace /measure_scale
  /measure_pushforward /open_subspace_measure.
congr (_ * mu _)%E; apply/seteqP; split.
- move=> y [dy [z uz eq]].
  pose p : B := Sub y (mem_set dy).
  have id : val p = y by rewrite /p SubK.
  exists p; last exact id.
  change (U (aer_contact_placement p)).
  have ep : aer_contact_placement p = z.
    by apply: val_inj; rewrite aer_contact_placement_val id -eq.
  by rewrite ep.
move=> _ [z uz <-]; split; first exact (set_valP z).
exists (aer_contact_placement z); first exact uz.
exact (aer_contact_placement_val z).
Qed.

(** Source for [aer_contact_placed_image]: blueprint eq:ct:stopping-q.
    On the ambient space this is precisely the translated
    restriction, with its scalar factor. *)
Theorem aer_contact_placed_image mu :
    measure_pushforward j (place mu) =
      measure_scale a (measure_pushforward (fun y : X => (y+d)%R)
        (measure_restrict mu D)).
Proof.
apply: funext=> U; rewrite /place /measure_scale /measure_pushforward
  /measure_restrict.
congr (_ * mu _)%E; apply/seteqP; split.
- move=> y [dy [z uz eq]]; split=> //.
  by change (U (y+d)); rewrite -eq.
move=> y [dy uy]; split=> //.
pose z : Z := Sub (y+d) (mem_set (inside dy)).
have id : (val z : X) = y+d by rewrite /z SubK.
exists z; last exact id.
change (U (val z)); by rewrite id.
Qed.

Local Lemma nonempty : exists y, D y.
Proof.
exists x; rewrite /metric_closed_ball /= mdistxx; by move: rp; lra.
Qed.

Hypothesis ap : 0 < a.

(** Source for [aer_contact_placed_laws]: blueprint eq:ct:node-hypotheses.
    The actual mass on the fourfold enlargement appears in
    the node budget. *)
Theorem aer_contact_placed_laws mu :
    is_measure mu -> is_radon_measure mu ->
    is_measure (place mu) /\ is_radon_measure (place mu) /\
    place mu setT = (a%:E * mu D)%E.
Proof.
move=> mm rm; rewrite aer_contact_placed_trace.
have facts := @aer_contact_trace_laws R V Z D aer_contact_placement a mu
  (@euclidean_closed_metric_ball_compact R n x (4*r)) nonempty
  (@compact_metric_subset_whole R V S (@aer_contact_cube_compact R n l))
  aer_contact_placement_continuous ap mm rm.
split; first exact facts.1.
split; first exact facts.2.
exact: aer_contact_trace_total.
Qed.
End Placement.
