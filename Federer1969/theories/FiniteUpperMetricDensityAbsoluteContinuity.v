(** Federer (1969), 4.1.28, p. 386,
    implication (5) to (4): finite
    metric density almost everywhere makes
    the original variation absolutely continuous
    with respect to Hausdorff measure.
    Reuse 2.10.19(1), p. 181,
    on the original countable finite-density
    bands, without assuming measurability
    of the tested null set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureAbsoluteContinuity RegularMeasureUP HausdorffMeasure
  HausdorffUpperMetricDensity MetricDensities MetricDensityNumericalBounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [finite_upper_metric_density_absolute_continuity]:
    the absolute-continuity step implicit in
    (5) implies (4) of 4.1.28,
    p. 386, by 2.10.19(1),
    p. 181. The original measure
    need not have finite total mass;
    only its upper density is finite
    almost everywhere. *)
Theorem finite_upper_metric_density_absolute_continuity
    (R : realType) (X : metricType R) m (mu : set X -> \bar R) :
  is_measure mu -> is_regular_measure mu ->
  measure_almost_everywhere mu [set x | upper_metric_density m mu x < +oo] ->
  is_absolutely_continuous_measure mu (@hausdorff_measure R X m).
Proof.
move=> hMu hRegular hFinite A hNull.
pose H := @hausdorff_measure R X m.
have hH := @hausdorff_measure_is_measure R X m.
pose Good := [set x | upper_metric_density m mu x < +oo].
pose E := fun j : nat => [set x | A x /\ upper_metric_density m mu x < (j%:R)%:E].
have hEach j : mu (E j) = 0.
  have hHNull : H (E j) = 0.
    apply: (measure_null_subset hH _ hNull) => x hx; exact: hx.1.
  have hBound := @federer_2_10_19_1 R X m mu (E j) j%:R hMu hRegular
    (fun x hx => hx.2).
  change (@hausdorff_measure R X m (E j) = 0) in hHNull.
  rewrite hHNull mule0 in hBound.
  apply/eqP; by rewrite eq_le hBound (measure_nonnegative hMu).
have hUnion : mu (\bigcup_j E j) = 0.
  apply: (measure_null_countable_union hMu (countableP setT)) => j _.
  exact: hEach.
have hCover : A `<=` (~` Good) `|` (\bigcup_j E j).
  move=> x hAx; case: (pselect (Good x)) => hAt; last by left.
  right.
  have hNonnegative := (@metric_densities_nonnegative R X m mu x hMu).2.
  have hNumber : upper_metric_density m mu x \is a fin_num.
    rewrite (ge0_fin_numE hNonnegative); exact: hAt.
  pose v := fine (upper_metric_density m mu x).
  have hValue : upper_metric_density m mu x = v%:E by rewrite /v fineK.
  have hV : (0 <= v)%R by move: hNonnegative; rewrite hValue lee_fin.
  have hBound : (v < (Num.bound v)%:R)%R := archi_boundP hV.
  exists (Num.bound v); first exact: Logic.I.
  split; first exact: hAx.
  by rewrite hValue lte_fin.
have hBad : mu (~` Good) = 0 := hFinite.
have hWhole := @measure_null_union R X mu hMu (~` Good) (\bigcup_j E j) hBad hUnion.
exact (@measure_null_subset R X mu hMu A ((~` Good) `|` (\bigcup_j E j)) hCover hWhole).
Qed.
