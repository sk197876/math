(** OpenAI (2026), Lemma 6.4. The selection at the derivative radii. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP
  CoveringFamilyLaws EuclideanMetricSeparability MeasureUP MeasureBasic
  EuclideanLebesgueDimensions EuclideanBallVolume EuclideanClosedBallVolume
  TopologicalBorel BorelRegularMeasureUP BallCoverMeasureBounds.
From OpenAI2026aer Require Import ChargeSelection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChargeDerivativeBalls.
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

(** Source for [aer_charge_derivative_balls]: blueprint
    pk:new-charge-balls, second selection. The measure
    h on the centres is estimated by ordinary volume on
    the union of the derivative balls. *)
Theorem aer_charge_derivative_balls (h : measure) (L b : R) :
    is_measure h -> 0 <= b -> (forall x, Z x -> u x <= L) ->
    (forall x, Z x -> (h (B x (3* u x)) <= (b*(u x)^+m)%:E)%E) ->
    (h Z <= (b/omega)%:E * vol D)%E.
Proof.
move=> mh bn bounded upper.
have [I [sub count dis cover]] := @aer_charge_selection R m Z u mp up L bounded.
have cn := divr_ge0 bn (ltW op).
apply: (@disjoint_reference_cover_measure_bound R X X vol h Z D I
  (fun x => B x (u x)) (fun x => B x (3* u x)) (b/omega) mv mh cn count
  _ _ _ dis).
- by move=> x zx; have [y [iy _ xy]] := @cover x zx; exists y.
- by move=> x ix y hy; exists x=> //; exact (sub _ ix).
- move=> x _; apply: (borel_regular_borel_measurable mv
    (euclidean_lebesgue_borel_regular R m)).
  apply: closed_borel_set; exact: metric_closed_ball_closed.
move=> x ix.
have zx := sub x ix.
apply: le_trans (@upper x zx) _.
by rewrite (euclidean_closed_ball_normalized_volume x (ltW (@up x zx)))
  -EFinM mulrA divfK ?(gt_eqF op).
Qed.
End ChargeDerivativeBalls.
