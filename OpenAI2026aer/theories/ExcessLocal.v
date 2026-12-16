(** OpenAI (2026), Lemma 5.1. Choice of a contact with a hit. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground TopologicalProductMaps InnerNorm InnerMetric
  InnerNormedTopology GrassmannAbbreviations EuclideanInnerProduct.
From OpenAI2026aer Require Import ContactCell ContactDomain.
From Federer Require Import CompactMetricSubset CompactMaximum
  MeasureUP MeasureBasic FiniteCoverMeasureBounds RadonMeasureUP MeasureSupport RadonSupport
  MeasureAlmostBasic MeasureScaleIntegral MeasurePushforward
  MeasureSubsetIntegral LebesgueScalarMeasure SummableRealFunctionUP
  BorelRegularMeasureUP RadonBorelRegularity TopologicalBorel.
From OpenAI2026aer Require Import ContactProbability ContactBorelSource
  ContactSolution.

From Federer Require Import EuclideanLebesgueDimensions EuclideanBallVolume
  MetricClosedBalls MeasureRestriction.
From OpenAI2026aer Require Import ContactTransfer ContactGaussian ContactRoom
  ContactBad ContactThreshold ExcessEntrance ExcessFailure ContactMeasure
  ContactHeatKernel ContactVisits LocalisationConclusion.
From Federer Require Import StieltjesDistributionFunction RealTotalCharacteristicBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section ExcessLocal.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation Y := (metric_product V [the metricType R of line]).
Local Notation W := [the metricType R of Y].
Local Notation measure := (set X -> \bar R).
Local Notation prob := (@aer_contact_probability R W).
Let pi := @fst X line.
Local Notation M := (@euclidean_lebesgue_measure R n).
Local Notation vol := (@euclidean_unit_ball_volume R n).
Local Notation B := (@aer_contact_ball_constant R n).
Local Notation finite := (@aer_contact_finite_measure R V).
Local Notation F l := (@aer_contact_average R n (@aer_contact_gaussian R n l)).
Local Notation cube l := (@aer_contact_cube R n l).
Local Notation entrance l O := (@aer_contact_entrance R V O (cube l)).

(** Source for [aer_excess_positive]: blueprint eq:ex:threshold-control. *)
Lemma aer_excess_positive (l : R) (nu : measure) x s :
    0 < l -> finite nu -> 0 < s -> 0 <= F l nu (x,s).
Proof.
move=> lp fn sp.
have mn := aer_contact_is_measure fn.
have zero := @constant_integral R X nu mn (aer_contact_finite fn) 0.
rewrite mul0r in zero.
apply: (@real_total_integral_le R X nu mn _ _ _ _ zero
  (@aer_contact_gaussian_integral R n l lp nu x s fn sp))=> y.
exact (ltW (@aer_contact_gaussian_positive R n l (x-y) s lp sp)).
Qed.

(** Source for [aer_excess_contact]: blueprint ex:new-path and
    eq:ex:threshold-control. The first scale is the lower
    limit of the contact integral. The second scale is where
    the level of the charge is prescribed. *)
Definition aer_excess_contact l (mu : measure) d c (w : X -> line)
    (L : X -> R -> R) eta (nu : measure) x s t :=
  cube l x /\ 0 < s /\ s <= t < c /\ 0 < w x /\
  F l mu (x,t) = d /\ (forall v, s <= v <= c -> F l mu (x,v) <= d) /\
  (eta/2)*F l nu (x,s) <= L x s /\
  forall v, s <= v <= c -> exists z, 0 <= z /\
    is_measure_subset_integral (@lebesgue_scalar_measure R) `[s,v]
      (real_total_integrand (fun u => u * (L x u - (eta/2)*F l nu (x,u))))
      z%:E.

Local Lemma excess_local_margin (a b : R) :
    a < b -> (0 < (b-a)/2) /\ ((a+(b-a)/2)%:E < b%:E)%E.
Proof. by move=> le; rewrite lte_fin; split; lra. Qed.

(** Source for [aer_excess_local]: blueprint ex:bottom.
    Use the original contact probability. Its projected
    charge bounds the mass of its part without a hit. *)
Theorem aer_excess_local :
    exists L0 : R, 0 < L0 /\
    forall (l : R) (mu : measure) (D : set X) (a d e c r : R)
      (w : X -> line) (L : X -> R -> R) (eta : R) (nu : measure) (m : R),
    0 < l -> finite mu -> is_radon_measure mu -> mu (~` cube l) = 0%E ->
    borel_set D -> 0 < a -> 0 < d -> 0 < e -> 0 < c <= r ->
    2*d <= B*a*vol ->
    (forall Z, Z `<=` D -> (a%:E * M Z <= mu Z)%E) ->
    (forall x, F l mu (x,c) < d) ->
    (forall x, cube l x -> 0 < w x -> @aer_contact_room R n l x 1) ->
    (forall x v, 0 < v ->
      L x v <= e*F l mu (x,v) + 2*F l (measure_restrict mu D) (x,v)) ->
    0 < eta -> finite nu -> 0 < m -> L0*e*fine (mu setT) < m ->
    (forall s O, @aer_contact_domain R V s c O ->
      @aer_contact_periodic_domain R n l O ->
      @aer_localisation_result R n O (cube l) m l r eta w L nu) ->
    exists x s t, aer_excess_contact l mu d c w L eta nu x s t.
Proof.
destruct (@aer_lemma_5_1 R n) as [L0 [kp strip]].
exists L0; split=> // l mu D a d e c r w L eta nu m
  lp fm rm null bd ap dp ep /andP[cp cr] price pay top room upper
  hp fn mp large contact.
pose u := (m-L0*e*fine (mu setT))/2.
have [up less] := excess_local_margin large.
destruct (strip l mu D a d e c u lp fm rm null bd ap dp ep cp up price pay top)
  as [s [sp all]].
destruct (all s (introT andP (conj sp (lexx _)))) as [O [H [dom per _ scales bottom]]].
destruct (contact s O dom per) as [sigma [pr [sub [hm [hr [mass [supp signs]]]]]]].
pose h := measure_scale m (measure_pushforward pi sigma).
have fh : finite h.
  constructor; first exact hm.
  - exact (@borel_regular_borel_measurable R V h hm (radon_borel_regular hm hr)).
  by rewrite /h mass ltry.
have hi x t (st : measure_support sigma (x,t)) :
    @aer_contact_room R n l x 1 /\
    F l h (x,t) <= e*F l mu (x,t)+2*F l (measure_restrict mu D) (x,t).
  have [scale _ _] := scales x t (sub _ st).1.
  have tp := lt_le_trans sp (andP scale).1.
  have [wx le _] := signs x t st (le_trans (andP scale).2 cr).
  split; first exact (room x (sub _ st).2.1 wx).
  have pos := mulr_ge0 (ltW (divr_gt0 hp (ltr0n R 2)))
    (@aer_excess_positive l nu x t lp fn tp).
  have hi0 : F l h (x,t) <= L x t by apply: (le_trans _ le); rewrite lerDl.
  exact (le_trans hi0 (upper x t tp)).
have bound := bottom m sigma mp pr sub fh hi.
have small : (measure_scale m sigma (entrance l O `\` H) < m%:E)%E.
  exact (le_lt_trans bound less).
destruct (@aer_excess_success R n (entrance l O) H m sigma
  mp pr sub small) as [x [t [st hit]]].
have [scale low stop] := scales x t (sub _ st).1.
have tp := lt_le_trans sp (andP scale).1.
have [wx le int] := signs x t st (le_trans (andP scale).2 cr).
case: pselect stop=> no stop; last by exfalso; exact (no hit).
have [v [tv eqn]] := stop.
exists x,t,v; split; first exact (sub _ st).2.1.
split=> //; split=> //; split=> //; split=> //; split=> //; split.
- apply: (le_trans _ le); rewrite lerDr; exact (@aer_excess_positive l h x t lp fh tp).
move=> z /andP[tz zc].
exact (int z (introT andP (conj tz (le_trans zc cr)))).
Qed.
End ExcessLocal.
