(** OpenAI (2026), Lemma 6.4. Comparison through the union of the derivative balls. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP
  CoveringFamilyLaws EuclideanMetricSeparability MeasureUP MeasureBasic
  EuclideanLebesgueDimensions EuclideanBallVolume EuclideanClosedBallVolume
  TopologicalBorel BorelRegularMeasureUP BallCoverMeasureBounds.
From OpenAI2026aer Require Import ChargeDerivativeBalls ChargeThresholdBalls.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChargeBalls.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Local Notation U := (@metric_open_ball R X).
Local Notation measure := (set X -> \bar R).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation mv := (euclidean_lebesgue_is_measure R m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation op := ((@euclidean_unit_ball_volumeE R m).2).
Variables (Z : set X) (r u : X -> R).
Local Notation D := (\bigcup_(x in Z) B x (u x)).
Hypotheses (mp : (0 < m)%N) (up : forall x, Z x -> 0 < u x)
  (small : forall x, Z x -> 2* u x <= r x).

(** Source for [aer_charge_balls]: blueprint pk:new-charge-balls.
    The two selections are independent. Compare the
    measures first with the volume of the same union
    of derivative balls and cancel the volume of the
    unit ball. The sets of centres may be arbitrary. *)
Theorem aer_charge_balls (h nu : measure) (E : set X) (L a b : R) :
    is_measure h -> is_measure nu -> 0 < a -> 0 <= b ->
    (forall x, Z x -> r x <= L) ->
    (forall x, Z x -> U x (r x) `<=` E) ->
    (forall x, Z x -> measure_measurable nu (U x (r x))) ->
    (forall x, Z x -> ((a*(r x)^+m)%:E <= nu (U x (r x)))%E) ->
    (forall x, Z x -> (h (B x (3* u x)) <= (b*(u x)^+m)%:E)%E) ->
    (h Z <= (4^+m/a* b)%:E * nu E)%E.
Proof.
move=> mh mn ap bn bounded inside meas lower upper.
have cap x (zx : Z x) : u x <= L.
  by move: (@bounded x zx) (@up x zx) (@small x zx); lra.
have first := @aer_charge_derivative_balls R m Z u mp up h L b mh bn cap upper.
have second := @aer_charge_threshold_balls R m Z r u mp up small
  nu E L a mn ap bounded inside meas lower.
have nn : (0 <= (b/omega)%:E)%E by rewrite lee_fin; exact (divr_ge0 bn (ltW op)).
apply: le_trans first _.
apply: le_trans (lee_wpmul2l nn second) _.
rewrite muleA -EFinM.
have eqn : b/omega*(omega*4^+m/a) = 4^+m/a* b.
  by field; rewrite ?(gt_eqF ap) ?(gt_eqF op).
by rewrite eqn.
Qed.
End ChargeBalls.
