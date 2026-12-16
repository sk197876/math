(** OpenAI (2026), proof of Proposition 4.3.
    Return the masses of balls to the original chart. *)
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

From Federer Require Import CoveringFamilyUP MeasureSupport.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section ChartBalls.
Variables (R : realType) (n : nat).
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
Local Notation centre := (@aer_contact_midpoint R n l).
Local Notation measure := (set X -> \bar R).
Local Notation d := (@aer_contact_displacement R n x r).
Variable a : R.
Local Notation place := (@aer_contact_placed_measure R n x r a).

Local Notation closed := (@metric_closed_ball R V).
Local Notation opened := (@metric_open_ball R V).
Variable mu : measure.
Local Notation image := (measure_pushforward j (place mu)).
Hypothesis rp : 0 < r.

(** Source for [aer_contact_unshift_distance]: blueprint eq:ct:cell-density.
    Translate both arguments of the distance. *)
Lemma aer_contact_unshift_distance (y z : X) :
    mdist y (z+d) = mdist (y-d) z.
Proof.
by rewrite -(@aer_contact_shift_distance R n (y-d) z d) subrK.
Qed.

(** Source for [aer_contact_unshift_centre]: blueprint eq:ct:cell-density. *)
Lemma aer_contact_unshift_centre (y : X) :
    mdist x (y-d) = mdist centre y.
Proof.
by rewrite -(@aer_contact_shift_distance R n x (y-d) d)
  aer_contact_displacement_centre subrK.
Qed.

(** Source for [aer_contact_placed_closed_ball]: blueprint eq:ct:cell-density.
    Intersect with the full node before measuring an arbitrary
    ball in the original chart. *)
Lemma aer_contact_placed_closed_ball y s :
    image (closed y s) = (a%:E * mu (D `&` closed (y-d)%R s))%E.
Proof.
rewrite (@aer_contact_placed_image R n x r a rp mu)
  /measure_scale /measure_pushforward /measure_restrict.
congr (_ * mu (_ `&` _))%E; apply: funext=> z.
by rewrite /preimage /metric_closed_ball /= aer_contact_unshift_distance.
Qed.

(** Source for [aer_contact_placed_open_ball]: blueprint eq:ct:cell-density.
    The formula also holds for open balls. *)
Lemma aer_contact_placed_open_ball y s :
    image (opened y s) = (a%:E * mu (D `&` opened (y-d)%R s))%E.
Proof.
rewrite (@aer_contact_placed_image R n x r a rp mu)
  /measure_scale /measure_pushforward /measure_restrict.
congr (_ * mu (_ `&` _))%E; apply: funext=> z.
by rewrite /preimage /metric_open_ball /= aer_contact_unshift_distance.
Qed.

(** Source for [aer_contact_placed_nested]: blueprint eq:ct:cell-density
    and eq:ct:cell-sum. For enlarged cells with room inside
    the node the intersection may be removed. *)
Theorem aer_contact_placed_nested y s :
    mdist centre y+s <= 4*r ->
    image (closed y s) = (a%:E * mu (closed (y-d)%R s))%E /\
    image (opened y s) = (a%:E * mu (opened (y-d)%R s))%E.
Proof.
move=> room.
have sub : closed (y-d) s `<=` D.
  move=> z near; apply: (le_trans (metric_triangle x (y-d) z)).
  rewrite aer_contact_unshift_centre.
  exact (le_trans (lerD (lexx _) near) room).
have sub' : opened (y-d) s `<=` D by move=> z hz; apply: sub; exact: ltW hz.
rewrite aer_contact_placed_closed_ball aer_contact_placed_open_ball
  (setIidr sub) (setIidr sub').
by split.
Qed.

(** Source for [aer_contact_placed_carried]: blueprint eq:ct:cell-sum.
    The translated restriction is carried by the closed
    fourfold enlargement around the midpoint. *)
Theorem aer_contact_placed_carried : is_measure mu ->
    image (~` closed centre (4*r)) = 0%E.
Proof.
move=> mm.
rewrite (@aer_contact_placed_image R n x r a rp mu)
  /measure_scale /measure_pushforward /measure_restrict.
have eq : D `&` ((fun y : X => y+d) @^-1` (~` closed centre (4*r))) = set0.
  apply/seteqP; split; last exact: sub0set.
  move=> z [near outside]; apply: outside.
  change (is_true (mdist centre (z+d) <= 4*r)).
  by rewrite -(@aer_contact_displacement_centre R n x r) aer_contact_shift_distance.
by rewrite eq (measure_empty mm) mule0.
Qed.
End ChartBalls.
