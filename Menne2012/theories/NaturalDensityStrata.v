(** Menne (2012), proof of Lemma 5.7(1), p. 30.
    The density conditions in the definitions of X_1 and X_2
    concern the actual common density of the weight measure.
    Construct the Borel tests for these conditions. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import MetricClosedBalls MetricDensities MetricUpperDensityBorel
  EuclideanBallVolume PositiveRadiusLimits ExtendedRealBounds
  ExtendedRealReciprocalBounds
  ExtendedRealOrderTopology CountableOrderIntervals MeasureDerivationContext
  TopologicalBorel BorelFamilyBasic PartialFunctionUP.
From Menne2012 Require Import BadBallMeasurability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section NaturalDensityStrata.
Variables (R : realType) (X : metricType R) (mu : set X -> \bar R) (m : nat).
Hypothesis hmu : is_derivation_measure mu.
Local Notation Ball := (@metric_closed_ball R X).
Local Notation radius j := (((j.+1%:R : R)^-1)%R).

Local Lemma ball_density_strict_sublevel x (r t : R) :
  (0 < r)%R ->
  (metric_ball_density m mu x r < t%:E) =
  (mu (Ball x r) < (t * (euclidean_unit_ball_volume R m * r^+m))%R%:E).
Proof.
move=> hr; pose d := (euclidean_unit_ball_volume R m * r^+m)%R.
have hd : (0 < d)%R := metric_ball_density_denominator_positive m hr.
rewrite -(lte_pmul2r (z := d%:E)) ?fin_numE ?lte_fin //.
by rewrite /metric_ball_density -/d inver (gt_eqF hd)
  -muleA -!EFinM mulVf ?gt_eqF // mule1.
Qed.

Theorem menne_lower_metric_density_sublevel_borel (b : R) :
  borel_set [set x | lower_metric_density m mu x < b%:E].
Proof.
pose U (q : rat) j := [set x | exists r,
  (0 < r < radius j)%R /\ metric_ball_density m mu x r < (ratr q : R)%:E].
have open_U q j : open (U q j).
  have e : U q j = \bigcup_(r in [set r : R | (0 < r < radius j)%R])
      [set x | metric_ball_density m mu x r < (ratr q : R)%:E].
    apply/seteqP; split=> x.
    - by move=> [r [hr bound]]; exists r.
    - by move=> [r hr bound]; exists r.
  rewrite e; apply: bigcup_open=> r /andP [hr _].
  have e_r : [set x | metric_ball_density m mu x r < (ratr q : R)%:E] =
      [set x | mu (Ball x r) <
        (ratr q * (euclidean_unit_ball_volume R m * r^+m))%R%:E].
    apply/seteqP; split=> x; by rewrite /= ball_density_strict_sublevel.
  rewrite e_r; exact: menne_closed_ball_strict_upper_open hmu (ltW hr).
have e : [set x | lower_metric_density m mu x < b%:E] =
    \bigcup_(q in [set q : rat | (ratr q < b)%R]) \bigcap_j U q j.
  apply/seteqP; split=> x.
  - move=> below.
    have [q [lt_q qb]] := @extended_rationals_order_dense R _ _ below.
    exists q; first by move: qb; rewrite lte_fin.
    move=> j _.
    have hj : (0 < radius j)%R by rewrite invr_gt0 ltr0n.
    have before_q := le_lt_trans (positive_radius_lower_ge_level
      (metric_ball_density m mu x) hj) lt_q.
    apply: contrapT=> no_small.
    have lower_bound : ((ratr q : R)%:E <= extended_real_inf
        (positive_radius_values (metric_ball_density m mu x) (radius j))).
      apply: extended_real_inf_greatest=> _ [r [hr ->]].
      rewrite leNgt; apply/negP=> small; apply: no_small.
      by exists r.
    by move: before_q; rewrite ltNge lower_bound.
  - move=> [q qb below].
    have hqb : ((ratr q : R)%:E < b%:E) by rewrite lte_fin.
    apply: le_lt_trans _ hqb.
    rewrite /lower_metric_density /positive_radius_lower_limit.
    apply: extended_real_sup_least=> _ [d [hd ->]].
    have [j small_j] := positive_reciprocal_nat_small hd.
    have [r [/andP [hr rj] h_r]] := below j I.
    have in_scale : positive_radius_values (metric_ball_density m mu x) d
        (metric_ball_density m mu x r).
      exists r; split=> //; apply/andP; split=> //.
      exact: lt_trans rj small_j.
    exact: le_trans (extended_real_inf_lower in_scale) (ltW h_r).
rewrite e; apply: borel_set_countable_union (countableP _) _=> q _.
apply: borel_set_countable_intersection (countableP _) _ _.
- by exists 0%N.
- by move=> j _; apply: open_borel_set; exact: open_U.
Qed.

Theorem menne_natural_density_stratum_borel k :
  borel_set [set x | partial_function_graph (metric_density m mu) x (k%:R : R)%:E].
Proof.
pose U x := (upper_metric_density m mu x : extended_real_line R).
have e : [set x | partial_function_graph (metric_density m mu) x (k%:R : R)%:E] =
    (U @^-1` [set (k%:R : R)%:E]) `\`
    [set x | lower_metric_density m mu x < (k%:R : R)%:E].
  apply/seteqP; split=> x /=.
  - by move=> [upper_k ->]; split=> //; rewrite ltxx.
  - move=> [upper_k lower_k]; split=> //; apply/eqP.
    have le_k := metric_densities_ordered m mu x.
    rewrite /U in upper_k; rewrite upper_k in le_k.
    by rewrite eq_le le_k /= leNgt; apply/negP.
rewrite e; apply: borel_set_difference; last exact: menne_lower_metric_density_sublevel_borel.
have singleton_closed : closed ([set (k%:R : R)%:E] : set (extended_real_line R)).
  exact/accessible_closed_set1/hausdorff_accessible/order_hausdorff.
have borel_U := metric_upper_density_borel m (derivation_measure_law hmu).
rewrite -[U @^-1` _]setCK preimage_setC.
apply: borel_set_complement.
exact: borel_U _ (closed_openC singleton_closed).
Qed.

End NaturalDensityStrata.
