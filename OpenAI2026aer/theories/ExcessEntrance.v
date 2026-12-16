(** OpenAI (2026), Lemma 5.1. The bottom of the entrance boundary. *)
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
  ContactBad ContactThreshold ExcessBottom ExcessFailure ExcessStripGaussian.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section ExcessEntrance.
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

(** Source for [aer_lemma_5_1]: OpenAI (2026), Lemma 5.1
    and blueprint ex:bottom. The exceptional set D pays at
    least a per unit volume. The error e is the coefficient
    on the good sheets. This is the uniform epsilon form of
    the upper limit assertion, for arbitrary h at each
    sufficiently small scale. *)
Theorem aer_lemma_5_1 :
    exists L : R, 0 < L /\
    forall (l : R) (mu : measure) (D : set X) (a d e c u : R),
    0 < l -> finite mu -> is_radon_measure mu -> mu (~` cube l) = 0%E ->
    borel_set D -> 0 < a -> 0 < d -> 0 < e -> 0 < c -> 0 < u ->
    2*d <= B*a*vol ->
    (forall Z, Z `<=` D -> (a%:E * M Z <= mu Z)%E) ->
    (forall x, F l mu (x,c) < d) ->
    exists r : R, 0 < r /\
    forall s, 0 < s <= r ->
    exists O H : set Y, [ /\ @aer_contact_domain R V s c O,
      @aer_contact_periodic_domain R n l O, compact (entrance l O `&` H),
      (forall x t, @aer_contact_boundary R V O (x,t) ->
        [ /\ s <= t <= c, forall v, t <= v <= c -> F l mu (x,v) <= d &
          if pselect (H (x,t)) then
            exists v, t <= v < c /\ F l mu (x,v) = d
          else t = s ]) &
      forall (m : R) (sigma : set Y -> \bar R),
        let h := measure_scale m (measure_pushforward pi sigma) in
        0 < m -> prob sigma -> measure_support sigma `<=` entrance l O ->
        finite h ->
        (forall x t, measure_support sigma (x,t) ->
          @aer_contact_room R n l x 1 /\
          F l h (x,t) <= e*F l mu (x,t) + 2*F l (measure_restrict mu D) (x,t)) ->
        (measure_scale m sigma (entrance l O `\` H) <=
          (L*e*fine (mu setT)+u)%:E)%E ].
Proof.
have [L [lp estimate]] := @aer_excess_bottom R n.
exists L; split=> // l mu D a d e c u pl fm rm null bd ap dp ep cp up price pay top.
have [r [rp bottom]] := estimate l mu D a d e u pl fm rm null bd ap dp ep up price pay.
exists (Num.min r (c/2)); split; first by rewrite lt_min rp divr_gt0 ?ltr0n.
move=> s /andP[sp sr]; rewrite le_min in sr.
have [short small] := andP sr.
have sc : s < c by lra.
have [O [H [dom per closedH control]]] :=
  @aer_excess_strip_gaussian R n l mu pl fm s c d sp sc top.
exists O,H; split=> //.
- exact (compact_closedI (@aer_contact_entrance_compact R V s c O dom _
    (@aer_contact_cube_compact R n l)) closedH).
move=> m sigma h mp pr sub fh signs.
pose T := pi @` (measure_support sigma `\` H).
have test x (tx : T x) : [ /\ @aer_contact_room R n l x 1, F l mu (x,s) <= d &
    F l h (x,s) <= e*F l mu (x,s) + 2*F l (measure_restrict mu D) (x,s) ].
  have [[z t] [st out] eqn] := tx; change (z = x) in eqn; subst z.
  have [range0 low stop] := control x t (sub _ st).1.
  have eqn : t = s by case: pselect stop=> // bad; exfalso; exact (out bad).
  subst t.
  have [room le] := signs x s st.
  by split=> //; exact (low s range0).
have bound := bottom s h T (introT andP (conj sp short)) fh test.
rewrite -lee_fin (@aer_contact_finite_value R V h fh T) in bound.
exact (le_trans (@aer_excess_failed_mass R n (entrance l O) H m sigma mp pr) bound).
Qed.
End ExcessEntrance.
