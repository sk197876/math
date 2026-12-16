(** Menne (2010), proof of Lemma 3.6, pp. 382–383. At
    sufficiently small common radii the finitely many balls
    are disjoint, so their normalised masses sum to the
    sum of the layer multiplicities. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals ereal topology lra.
From Federer Require Import MetricClosedBalls CoveringFamilyUP MeasureUP MeasureBasic
  MeasureFiniteAdditivity EuclideanBallVolume FiniteMetricSeparation FinitePositiveRadiusCutoff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerSmallBallSum.
Variables (R : realType) (X : metricType R).
Variable F : {fset X}.
Local Notation B x r := (@metric_open_ball R X x r).

Lemma menne_3_6_small_balls_disjoint :
  exists d : R, 0 < d /\ forall r x y, r < d -> x \in F -> y \in F -> x != y ->
    forall z, B x r z -> B y r z -> False.
Proof.
have [d [d0 separates]] := @finite_metric_points_separated R X F.
exists (d/2); split; first by rewrite divr_gt0 ?ltr0n.
move=> r x y rd Fx Fy different z Bxz Byz.
have separation := separates x y Fx Fy different.
have triangle := metric_triangle x z y.
rewrite (metric_sym z y) in triangle.
change (is_true (mdist x z < r)) in Bxz.
change (is_true (mdist y z < r)) in Byz.
lra.
Qed.

Theorem menne_3_6_small_ball_multiplicity_sum (n : nat) (mu : set X -> \bar R) (theta : F -> nat) :
  is_measure mu ->
  (forall x rho, x \in F -> 0 < rho -> measure_measurable mu (B x rho)) ->
  (forall i : F, exists d, 0 < d /\ forall r, 0 < r < d ->
    mu (B (val i) r) = ((theta i)%:R*(euclidean_unit_ball_volume R n*r^+n))%:E) ->
  exists d, 0 < d /\ forall r, 0 < r < d ->
    mu (\bigcup_(x in [set` F]) B x r) =
      ((((\sum_(i : F) theta i)%N)%:R)*(euclidean_unit_ball_volume R n*r^+n))%:E.
Proof.
move=> measure_mu measurable small.
have [b [b0 disjoint]] := menne_3_6_small_balls_disjoint.
have [d [d0 good]] := @finite_common_positive_radius_bound R F
  (fun i r => mu (B (val i) r) = ((theta i)%:R*(euclidean_unit_ball_volume R n*r^+n))%:E) small.
exists (Num.min b d); split; first by rewrite lt_min b0 d0.
move=> r /andP[r0]; rewrite lt_min=> /andP[rb rd].
rewrite (@measure_finite_disjoint_additivity R X X mu measure_mu (fun x => B x r) F
  (fun x Fx => measurable x r Fx r0) (fun x y => disjoint r x y rb)) big_seq_fsetE.
have each := good r (andb_true_intro (conj r0 rd)).
under eq_bigr do rewrite each.
by rewrite sumEFin -big_distrl -natr_sum.
Qed.

End MultilayerSmallBallSum.
