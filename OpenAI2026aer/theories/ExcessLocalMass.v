(** OpenAI (2026), Lemma 5.1 and Lemma 6.4.
    The projected mass of the contacts with a hit. *)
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
  ContactHeatKernel ContactVisits LocalisationConclusion ExcessLocal ExcessHits.
From Federer Require Import StieltjesDistributionFunction RealTotalCharacteristicBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section ExcessLocalMass.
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

(** Source for [aer_excess_local_mass]: blueprint ex:bottom,
    ex:new-path and pk:contact-charge. Reserve the amount p
    twice, first for the bottom and then for the hitting set. *)
Theorem aer_excess_local_mass :
    exists L0 : R, 0 < L0 /\
    forall (l : R) (mu : measure) (D : set X) (a d e c r : R)
      (w : X -> line) (L : X -> R -> R) (eta : R) (nu : measure) (m p K : R),
    0 < l -> finite mu -> is_radon_measure mu -> mu (~` cube l) = 0%E ->
    borel_set D -> 0 < a -> 0 < d -> 0 < e -> 0 < c <= r ->
    2*d <= B*a*vol ->
    (forall Z, Z `<=` D -> (a%:E * M Z <= mu Z)%E) ->
    (forall x, F l mu (x,c) < d) ->
    (forall x, cube l x -> 0 < w x -> @aer_contact_room R n l x 1) ->
    (forall x v, 0 < v ->
      L x v <= e*F l mu (x,v) + 2*F l (measure_restrict mu D) (x,v)) ->
    (forall x t, 0 < t -> L x t <= K*F l mu (x,t)) ->
    0 <= K -> 0 < eta -> finite nu -> 0 < m -> 0 < p ->
    L0*e*fine (mu setT)+p+p <= m ->
    (forall s O, @aer_contact_domain R V s c O ->
      @aer_contact_periodic_domain R n l O ->
      @aer_localisation_result R n O (cube l) m l r eta w L nu) ->
    exists (h : measure) (E : set X),
      [ /\ finite h, is_radon_measure h, (p%:E <= h E)%E &
        forall x, E x -> exists s t,
        @aer_excess_contact R n l mu d c w L eta nu x s t /\ F l h (x,s) <= K*d ].
Proof.
destruct (@aer_lemma_5_1 R n) as [L0 [kp strip]].
exists L0; split=> // l mu D a d e c r w L eta nu m p K
  lp fm rm null bd ap dp ep /andP[cp cr] price pay top room upper
  major kn hp fn mp pp large contact.
destruct (strip l mu D a d e c p lp fm rm null bd ap dp ep cp pp price pay top)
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
    (@aer_excess_positive R n l nu x t lp fn tp).
  have hi0 : F l h (x,t) <= L x t by apply: (le_trans _ le); rewrite lerDl.
  exact (le_trans hi0 (upper x t tp)).
have bound := bottom m sigma mp pr sub fh hi.
pose E := pi @` (measure_support sigma `&` H).
have high : (p%:E <= h E)%E :=
  @aer_excess_hits R n (entrance l O) H m sigma mp pr
    (L0*e*fine (mu setT)+p) p sub bound large.
exists h,E; split=> // x [[y t] [st hit] eqn].
change (y = x) in eqn; subst y.
have [scale low stop] := scales x t (sub _ st).1.
have tp := lt_le_trans sp (andP scale).1.
have [wx le int] := signs x t st (le_trans (andP scale).2 cr).
case: pselect stop=> no stop; last by exfalso; exact (no hit).
have [v [tv eqn0]] := stop.
exists t,v; split; last first.
- have pos := mulr_ge0 (ltW (divr_gt0 hp (ltr0n R 2)))
    (@aer_excess_positive R n l nu x t lp fn tp).
  have hi0 : F l h (x,t) <= L x t by apply: (le_trans _ le); rewrite lerDl.
  exact (le_trans hi0 (le_trans (major x t tp) (ler_wpM2l kn (low t (introT andP (conj (lexx t) (andP scale).2)))))).
split; first exact (sub _ st).2.1.
split=> //; split=> //; split=> //; split=> //; split=> //; split.
- apply: (le_trans _ le); rewrite lerDr; exact (@aer_excess_positive R n l h x t lp fh tp).
move=> z /andP[tz zc].
exact (int z (introT andP (conj tz (le_trans zc cr)))).
Qed.
End ExcessLocalMass.
