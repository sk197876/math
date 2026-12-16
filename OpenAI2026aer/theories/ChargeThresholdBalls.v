(** OpenAI (2026), Lemma 6.4. The selection at the threshold radii. *)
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

Section ChargeThresholdBalls.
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

(** Source for [aer_charge_threshold_balls]: blueprint
    eq:pk:cb:first and eq:pk:cb:measures. Every derivative
    ball lies in a fourfold enlargement of one of the
    selected threshold balls. *)
Theorem aer_charge_threshold_balls (nu : measure) (E : set X) (L a : R) :
    is_measure nu -> 0 < a -> (forall x, Z x -> r x <= L) ->
    (forall x, Z x -> U x (r x) `<=` E) ->
    (forall x, Z x -> measure_measurable nu (U x (r x))) ->
    (forall x, Z x -> ((a*(r x)^+m)%:E <= nu (U x (r x)))%E) ->
    (vol D <= (omega*4^+m/a)%:E * nu E)%E.
Proof.
move=> mn ap bounded inside meas lower.
have rp x (zx : Z x) := lt_le_trans (mulr_gt0 (ltr0n R 2) (@up x zx)) (@small x zx).
have [I [sub count dis cover]] := @aer_charge_selection R m Z r mp rp L bounded.
have cn := ltW (divr_gt0 (mulr_gt0 op (exprn_gt0 m (ltr0n R 4))) ap).
apply: (@disjoint_reference_cover_measure_bound R X X nu vol D E I
  (fun x => U x (r x)) (fun x => B x (4* r x)) (omega*4^+m/a)
  mn mv cn count).
- move=> y [x zx xy].
  have [z [iz rad dist]] := @cover x zx.
  exists z=> //.
  have le : u x <= r z by move: (@small x zx) rad; lra.
  apply: le_trans (metric_triangle z x y) _.
  by apply: le_trans (lerD dist (le_trans xy le)) _; lra.
- by move=> x ix; exact (@inside _ (sub _ ix)).
- by move=> x ix; exact (@meas _ (sub _ ix)).
- move=> x y ix iy ne; apply/seteqP; split=> z.
  + move=> [xz yz].
    have both : (B x (r x) `&` B y (r y)) z := conj (ltW xz) (ltW yz).
    by rewrite (@dis x y ix iy ne) in both.
  by move=> [].
move=> x ix.
have zx := sub x ix.
have nn : (0 <= (omega*4^+m/a)%:E)%E by rewrite lee_fin.
apply: le_trans _ (lee_wpmul2l nn (@lower _ zx)).
rewrite (euclidean_closed_ball_normalized_volume x
  (ltW (mulr_gt0 (ltr0n R 4) (@rp x zx)))) -EFinM lee_fin.
by rewrite exprMn !mulrA divfK ?(gt_eqF ap).
Qed.
End ChargeThresholdBalls.
