(** Federer (1969), 2.10.19(3), p. 181, for characteristic
    boundaries in 4.5.6. A Radon null set with positive upper
    density has zero Hausdorff measure in that density degree. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureFiniteClosure
  MeasureAlmostBasic RadonMeasureUP MetricDensities ExtendedRealOrderTopology
  SphericalMetricDensityTheorems HausdorffRestrictedDensity
  HausdorffMeasure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

(** Source for [subgraph_core_positive_density_hausdorff_null]:
    the null exceptional set in a characteristic boundary as used
    in 4.5.6, p. 478, from the spherical density bound of 2.10.19(3). *)
Lemma subgraph_core_positive_density_hausdorff_null (R : realType)
    (X : metricType R) m (mu : set X -> \bar R) (A : set X) :
  is_measure mu -> is_radon_measure mu -> mu A = 0 ->
  (forall x, A x -> 0 < upper_metric_density m mu x) ->
  @hausdorff_measure R X m A = 0.
Proof.
move=> hm hRad hA hD.
pose J := [set q : rat | (0 < (ratr q : R))%R].
pose B q := A `&` [set x | (ratr q : R)%:E < upper_metric_density m mu x].
have hEq : A = \bigcup_(q in J) B q.
  apply/seteqP; split.
  - move=> x hx.
    have [q [hq hqx]] := @extended_rationals_order_dense R _ _ (hD x hx).
    exists q.
      change (is_true (0 < (ratr q : R))%R).
      by move: hq; rewrite lte_fin.
    by split.
  by move=> x [q _ [hx _]].
suff hNull (q : rat) : J q -> @hausdorff_measure R X m (B q) = 0.
  have hUnion := @measure_null_countable_union R X [the choiceType of (rat :
    Type)]
    (@hausdorff_measure R X m) (@hausdorff_measure_is_measure R X m) J B
    (countableP J) hNull.
  by rewrite -hEq in hUnion.
move=> hq.
apply: hausdorff_null_of_spherical_null.
have hPos : (0 < (ratr q : R))%R := hq.
have hClosed (K : set X) : closed K -> measure_measurable mu K.
  move=> hK; rewrite -[K]setCK.
  exact: measure_measurable_complement (radon_open_measurable hRad (closed_openC
    hK)).
have hBound : (ratr q : R)%:E * @spherical_measure R X m (B q) <= mu A.
  apply: (@radon_outer_greatest R X mu hRad A _) => V hV hAV.
  apply: (@federer_2_10_19_3 R X m mu (B q) V (ratr q) hm hClosed hV).
  - by move=> x [hx _]; exact: hAV x hx.
  by move=> x [_ hx].
rewrite hA -(lee_pdivlMl _ _ hPos) mule0 in hBound.
apply/eqP; rewrite eq_le hBound /=.
exact: measure_nonnegative (@spherical_measure_is_measure R X m) _.
Qed.
