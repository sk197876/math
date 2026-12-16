(** Menne (2010), proof of Lemma 3.6, pp. 381–382. Reduce a
    counterexample to at most Q support centres, and select a
    radius strictly inside the outer radius whose rescaling gives
    the two comparison masses on the unit ball union. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals ereal topology.
From Federer Require Import MetricClosedBalls CoveringFamilyUP MetricDensities MeasureSupport
  MeasureUP MeasureBasic RadonMeasureUP EuclideanBallVolume NonnegativeSum.
From Menne2010 Require Import MultilayerCentreSelection MultilayerInitialDensity MultilayerFirstCrossing.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerCounterexampleRadius.
Variables (R : realType) (X : metricType R) (n : nat).
Variables (mu : set X -> \bar R) (S : set X).
Local Notation density := (lower_metric_density n mu).
Local Notation B x t := (@metric_open_ball R X x t).
Local Notation U F t := (\bigcup_(x in F) B x t).
Local Notation omega := (euclidean_unit_ball_volume R n).

Theorem menne_3_6_finite_counterexample_radius (Q : nat) (c d h r : R) :
  is_measure mu -> is_radon_measure mu -> c <= d -> 0 <= c -> c < h*Q%:R -> 0 < r ->
  (forall x u, 0 < u -> measure_measurable mu (@metric_closed_ball R X x u)) ->
  (forall x, S x -> measure_support mu x -> (h%:E <= density x)%E) ->
  (c%:E < nonnegative_sum S density)%E ->
  (mu (U S r) < (d * omega * r^+n)%:E)%E ->
  exists (F : {fset X}) (t : R),
    [ /\ (forall x, x \in F -> S x /\ measure_support mu x), (#|` F | <= Q)%N,
      F != fset0, 0 < t < r & (mu (U [set` F] t) <= (d * omega * t^+n)%:E)%E /\
      forall u, 0 < u <= t -> ((c * omega * u^+n)%:E <= mu (U [set` F] u))%E ].
Proof.
move=> measure_mu radon_mu cd c0 enough r0 measured lower density_sum counterexample.
have [F [b [centres cardinal b_lower b_sum]]] :=
  @menne_3_6_select_bounded_centres R X n mu S Q c h measure_mu c0 enough lower density_sum.
have nonempty : F != fset0.
  apply/negP=> /eqP empty_F.
  have empty : (\sum_(i : F) b i) = 0.
    apply: big1=> i _; exfalso.
    have card_zero : #|`F| = 0%N by rewrite empty_F cardfs0.
    have card_pos : (0 < #|`F|)%N.
      by rewrite cardfs_gt0; apply/fset0Pn; exists (val i); exact: valP.
    by move: card_pos; rewrite card_zero.
  by move: b_sum; rewrite empty ltNge c0.
have [a [a0 initial]] := @menne_3_6_initial_ball_union_bound R X n F mu b c measure_mu
  (fun x u _ u0 => measured x u u0) b_lower c0 b_sum.
have included : U [set` F] r `<=` U S r by move=> y [x Fx close]; exists x=> //; exact: (centres x Fx).1.
have failure := le_lt_trans (@measure_mono R X mu measure_mu _ _ included) counterexample.
have [t [range [upper earlier]]] := @menne_3_6_comparison_radius R X n [set` F] mu c d a r
  measure_mu radon_mu cd a0 r0 initial failure.
by exists F, t; split=> //; split.
Qed.

End MultilayerCounterexampleRadius.
