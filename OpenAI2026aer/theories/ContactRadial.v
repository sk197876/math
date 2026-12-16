(** OpenAI (2026), proof of Proposition 4.3.
    Radial comparison on all the closed balls up to a
    prescribed radius. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MeasureUP MeasureBasic
  MeasureSplit TopologicalBorel.
From OpenAI2026aer Require Import ContactBorelSource.
From Federer Require Import MeasureIntegralUP MeasureIntegralComparison
  PartialExtendedOrderLoci MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureCharacteristicIntegral.
From Federer Require Import MetricClosedBalls.
From OpenAI2026aer Require Import ContactLayers.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Radial.
Variable R : realType.
Variable X : metricType R.
Variables h nu : set X -> \bar R.
Hypotheses (fh : @aer_contact_finite_measure R X h)
  (fn : @aer_contact_finite_measure R X nu).
Variable D : set X.
Hypothesis null : nu (~` D) = 0%E.
Variable x : X.
Variables r p : R.
Hypothesis rp : 0 < r.
Hypothesis pp : 0 <= p.
Local Notation line := (real_line_metric R).
Local Notation ball := (@metric_closed_ball R X x).
Variable P : line -> line.
Hypothesis cont : continuous P.
Hypothesis down : forall a b, 0 <= a -> a <= b -> P b <= P a.
Hypothesis bad : forall s, 0 < s <= r ->
  p*fine (nu (ball s)) <= fine (h (ball s)).
Variables f g : X -> R.
Hypothesis upper : forall y, D y -> f y <= P (mdist x y).
Hypothesis far : forall y, D y -> r < mdist x y -> f y <= 0.
Hypothesis lower : forall y, P (mdist x y) <= g y.

Local Lemma radius (t : R) : t < P 0 ->
    exists s, 0 < s <= r /\ t <= P s /\
      forall u, s < u -> u <= r -> P u <= t.
Proof.
move=> top.
case: (leP t (P r))=> endp.
- exists r; split; first by rewrite rp lexx.
  split=> // u su ur; by lra.
have range : Num.min (P 0) (P r) <= t <= Num.max (P 0) (P r).
  have le := @down 0 r (lexx _) (ltW rp).
  by rewrite min_r // max_l // (ltW endp) (ltW top).
have [s ss eq] := @IVT R P 0 r t (ltW rp) (continuous_subspaceT cont) range.
move: ss; rewrite /= in_itv /= => /andP[sp sr].
exists s; split.
- have ne : s != 0 by apply/eqP=> z; rewrite z in eq; rewrite -eq ltxx in top.
  by rewrite lt_neqAle eq_sym ne sp sr.
split; first by rewrite eq.
move=> u su _; by rewrite -eq; exact (@down s u sp (ltW su)).
Qed.

(** Source for [aer_contact_radial]: blueprint eq:ct:bad-tail.
    A layer which reaches the boundary of the ball is
    counted on the whole ball. This includes the residual
    boundary weight in the layer argument. *)
Theorem aer_contact_radial (a c : R) :
    (forall y, 0 <= g y) ->
    is_measure_integral nu (real_total_integrand f) a%:E ->
    is_measure_integral h (real_total_integrand g) c%:E ->
    p*a <= c.
Proof.
move=> gp fi gi.
have bound y (dy : D y) : f y <= P 0 :=
  le_trans (@upper y dy) (@down _ _ (lexx _) (mdist_ge0 x y)).
apply: (@aer_contact_layers R X h nu fh fn p (P 0) pp D null f g
  bound gp _ _ _ fi gi)=> t tp.
case: (ltP t (P 0))=> top; last first.
  exists set0; split; first exact (closed_borel_set closed0).
  split; first by move=> y dy gt; have := bound y dy; lra.
  split; first by move=> y [].
  by rewrite (measure_empty (aer_contact_is_measure fn))
    (measure_empty (aer_contact_is_measure fh)) /= mulr0 lexx.
have [s [sr [le last]]] := @radius t top.
exists (ball s); split.
- exact (closed_borel_set (@metric_closed_ball_closed R X x s)).
split.
- move=> y dy gt; rewrite /metric_closed_ball /= leNgt; apply/negP=> sy.
  case: (leP (mdist x y) r)=> ry.
  + have hi := le_trans (@upper y dy) (last _ sy ry); by lra.
  + have := @far y dy ry; by lra.
split; last exact (@bad s sr).
move=> y byx.
exact (le_trans le (le_trans
  (@down (mdist x y) s (mdist_ge0 x y) byx) (lower y))).
Qed.
End Radial.
