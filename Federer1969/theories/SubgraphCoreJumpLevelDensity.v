(** Federer (1969), 4.5.9(16),(17), p. 490. Every level strictly
    between the approximate limits has positive upper density of
    both its superlevel set and its complement at the jump point. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric EuclideanLebesgueDimensions EuclideanClosedBallVolume
  EuclideanNoncenteredVitali MeasureUP MeasureBasic MeasureRestriction
  MeasureSetDensity CenteredBallRelations CenteredZeroDensityCriterion
  MetricClosedBalls MetricDensities MetricDensityZero
    MetricDensityNumericalBounds
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages
  MeasureApproximateOrderLimits SubgraphCurrentHead SubgraphCurrentBorel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreJumpLevelDensity.
Variable R : realType.
Variable n : nat.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation V := (@centered_closed_ball_relation R [the metricType R of X]).

(** Source for [subgraph_core_centered_zero_of_upper_zero]: the
    metric upper density vanishes precisely enough to be a zero
    threshold in 2.9.12 as used in Federer 4.5.9, p. 490. *)
Lemma subgraph_core_centered_zero_of_upper_zero (A : set X) (a : X) :
  upper_metric_density n (measure_restrict Leb A) a = 0%E ->
  partial_function_graph (measure_set_density Leb V A) a 0%E.
Proof.
move=> hZero.
apply: (@centered_small_mass_zero_density R [the metricType R of X] Leb A a hm).
- move=> x r hr; split; first exact: euclidean_closed_ball_positive.
  by rewrite euclidean_closed_ball_normalized_volume ?fin_numE ?ltW.
move=> c hc.
have hc2 : 0 < c / 2 by rewrite divr_gt0 // ltr0n.
have hMeas := measure_restrict_is_measure hm A.
have [d [hd hSmall]] := (@metric_upper_density_zero_iff_small R
  [the metricType R of X] n (measure_restrict Leb A) a hMeas).1 hZero _ hc2.
exists d; split; first exact hd.
move=> r hr hrd.
have hrr : 0 < r < d by apply/andP; split.
have h := @metric_ball_density_value_bound R [the metricType R of X] n
  (measure_restrict Leb A) a r (c/2) hr (hSmall r hrr).
apply: le_lt_trans h _.
rewrite euclidean_closed_ball_normalized_volume ?ltW // -EFinM lte_fin.
rewrite ltr_pM2r ?metric_ball_density_denominator_positive //; lra.
Qed.

Variable f : R_n R n -> R.
Local Notation lo := (subgraph_current_lower f).
Local Notation hi := (subgraph_current_upper f).
Local Notation fE := (subgraph_current_function f).
Local Notation Q s := ([set x : X | s <= f x]).

(** Source for [subgraph_core_between_levels_mixed]: the initial
    containment in the proof of 4.5.9(16), p. 490. The middle level
    lies between strict approximate limits and its two phase densities
    are both positive. *)
Theorem subgraph_core_between_levels_mixed (a : X) (s : R) :
  (lo a < s%:E < hi a)%E ->
  (0 < upper_metric_density n (measure_restrict Leb (Q s)) a)%E /\
  (0 < upper_metric_density n (measure_restrict Leb (~` Q s)) a)%E.
Proof.
move=> /andP [hsL hsU].
have eUpper : ~` partial_function_preimage fE [set y | (y <= s%:E)%E] =
    [set x : X | s < f x].
  rewrite /subgraph_current_function partial_function_total_preimage.
  apply/seteqP; split=> x.
  - change (~ ((f x)%:E <= s%:E)%E -> s < f x).
    by rewrite lee_fin ltNge; move/negP.
  change (s < f x -> ~ ((f x)%:E <= s%:E)%E).
  by rewrite lee_fin ltNge; move/negP.
have eLower : ~` partial_function_preimage fE [set y | (s%:E <= y)%E] = ~` Q s.
  by rewrite /subgraph_current_function partial_function_total_preimage;
    apply/seteqP; split=> x; rewrite /= lee_fin.
have hPos (B : set X) :
    upper_metric_density n (measure_restrict Leb B) a <> 0%E ->
    (0 < upper_metric_density n (measure_restrict Leb B) a)%E.
  move=> hn; case: ltP=> // hneg; exfalso; apply hn; apply/eqP.
  by rewrite eq_le hneg (@metric_densities_nonnegative R [the metricType R of X]
    n _ a (measure_restrict_is_measure hm B)).2.
have hu := @measure_approximate_upper_limit_law R [the metricType R of X]
  Leb V fE a.
have hl := @measure_approximate_lower_limit_law R [the metricType R of X]
  Leb V fE a.
split; apply: hPos => hZero.
- have h := subgraph_core_centered_zero_of_upper_zero hZero.
  have hThreshold : measure_approximate_upper_thresholds Leb V fE a s%:E.
    rewrite /measure_approximate_upper_thresholds /= eUpper.
    apply: (@subgraph_current_zero_density_mono R n _ (Q s) a _ h).
    by move=> x /ltW.
  have hBad := hu.1 _ hThreshold.
  by move: hsU; rewrite ltNge hBad.
have h := subgraph_core_centered_zero_of_upper_zero hZero.
have hThreshold : measure_approximate_lower_thresholds Leb V fE a s%:E.
  by rewrite /measure_approximate_lower_thresholds /= eLower.
have hBad := hl.1 _ hThreshold.
by move: hsL; rewrite ltNge hBad.
Qed.
End SubgraphCoreJumpLevelDensity.
