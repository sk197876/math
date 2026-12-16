(** Menne (2010), proof of Lemma 3.15(5), p. 396.
    Transfer the mass bound from nearby fibres to the finite
    limiting fibre. First include the old balls in enlarged
    balls at the limit centres, then decrease the enlargement. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal topology lra.
From Federer Require Import MetricClosedBalls FinitePositiveRadiusCutoff
  ExtendedRealReciprocalBounds EuclideanBallVolume
  MeasureUP MeasureBasic MeasureContinuityAbove
  BorelRegularMeasureUP TopologicalBorel BorelFamilyBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FibreMassLimit.
Variables (R : realType) (X : metricType R) (I : finType).
Variable x : I -> X.
Local Notation Ball := (@metric_closed_ball R X).
Local Notation balls t := (\bigcup_i Ball (x i) t).

Local Lemma finite_ball_union_intersection (t : R) :
  (\bigcap_j balls (t+(j.+1%:R : R)^-1)) = balls t.
Proof.
apply/seteqP; split=> z.
- move=> near_all; apply: contrapT=> outside.
  have each i : exists e : R, 0 < e /\ forall d, 0 < d < e -> ~ Ball (x i) (t+d) z.
    have above : t < mdist (x i) z.
      rewrite ltNge; apply/negP=> hz; apply: outside.
      by exists i.
    exists (mdist (x i) z-t); split; first by rewrite subr_gt0.
    by move=> d /andP [_ le_d] zd; change (is_true (mdist (x i) z <= t+d)) in zd; lra.
  have [e [e0 all_e]] := @finite_common_positive_radius_bound R I
    (fun i d => ~ Ball (x i) (t+d) z) each.
  have [j hj] := positive_reciprocal_nat_small e0.
  have [i _ zi] := near_all j Logic.I.
  apply: (all_e _ _ i zi).
  by rewrite invr_gt0 ltr0n hj.
- move=> [i _ zi] j _; exists i=> //.
  have radius : t <= t+(j.+1%:R : R)^-1 by rewrite lerDl invr_ge0 ler0n.
  exact: le_trans zi radius.
Qed.

(** Source for [menne_3_15_fibre_mass_through_limit]: Menne (2010),
    proof of Lemma 3.15(5), p. 396. Only the direction of Hausdorff
    approximation from each old centre to the limiting fibre is used
    in the ball inclusion. *)
Theorem menne_3_15_fibre_mass_through_limit
    (mu : set X -> \bar R) (Qidx : set (set X)) (b : \bar R) (t : R) :
  is_measure mu -> is_borel_regular_measure mu -> (mu setT < +oo)%E ->
  (forall e, 0 < e -> exists A, Qidx A /\ forall y, A y -> exists i, mdist (x i) y < e) ->
  (forall A, Qidx A -> (b <= mu (\bigcup_(y in A) Ball y t))%E) ->
  (b <= mu (balls t))%E.
Proof.
move=> measure_mu regular_mu finite_mu nearby bound.
pose F j := balls (t+(j.+1%:R : R)^-1).
have measurable_F j : measure_measurable mu (F j).
  apply: (@borel_regular_borel_measurable R X mu measure_mu regular_mu).
  apply: borel_set_countable_union (countableP [set: I]) _=> i _.
  exact: closed_borel_set (@metric_closed_ball_closed R X _ _).
have decreasing j k : (j <= k)%N -> F k `<=` F j.
  move=> jk z [i _ zi]; exists i=> //.
  have jp : 0 < (j.+1%:R : R) by rewrite ltr0n.
  have kp : 0 < (k.+1%:R : R) by rewrite ltr0n.
  have inv : ((k.+1%:R : R)^-1 <= (j.+1%:R : R)^-1).
    by rewrite (lef_pV2 kp jp) ler_nat.
  exact: le_trans zi (lerD (lexx t) inv).
have finite_first := le_lt_trans (measure_mono measure_mu (subsetT (F 0%N))) finite_mu.
have limit := @measure_continuity_above R X mu measure_mu F measurable_F decreasing finite_first.
have lower_F j : (b <= mu (F j))%E.
  pose e := (j.+1%:R : R)^-1.
  have e0 : 0 < e by rewrite invr_gt0 ltr0n.
  have [A [is_A approximates]] := nearby e e0.
  apply: le_trans (bound A is_A) (measure_mono measure_mu _).
  move=> z [y Ay yz]; have [i yi] := approximates y Ay.
  exists i=> //.
  apply: le_trans (metric_triangle (x i) y z) _.
  by change (mdist (x i) y + mdist y z <= t+e); rewrite [t+e]addrC;
    exact: lerD (ltW yi) yz.
rewrite leNgt; apply/negP=> below.
have inf_below : (mu (\bigcap_j F j) < b)%E.
  by rewrite /F finite_ball_union_intersection.
have [j hj] := limit.2.2 b inf_below.
by move: (hj j (leqnn j)); rewrite ltNge lower_F.
Qed.

End FibreMassLimit.
