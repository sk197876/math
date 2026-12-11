(** Federer (1969), 4.5.9(5), p. 491. The original upper
    density for unrestricted Hausdorff content is positive at
    almost every point of the two finite endpoint graphs. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric MetricClosedBalls MetricDensities MetricDensityZero
  MetricDensityNumericalBounds MeasureUP MeasureBasic MeasureRestriction
  MeasureAlmostBasic HausdorffMeasure HausdorffLengthUP HausdorffDiameterCost
  MetricScaleEnvelope HausdorffSubcriticalMetricDensity
  SubmanifoldCompactChartExistence
  SubgraphCoreEndpointContentDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreEndpointContentCarrier.
Variable R : realType.
Variables n m : nat.
Local Notation hInner := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hInner).
Local Notation H := (@hausdorff_measure R X m).
Local Notation hH := (@hausdorff_measure_is_measure R X m).
Local Notation phi := (@hausdorff_scale_measure R X m +oo%E).
Variable D : set X.
Local Notation L := [set x : X |
  (0 < @upper_metric_density R X m (measure_restrict phi D) x)%E].

(** Source for [subgraph_core_endpoint_content_carrier]: the
    localization to bounded sets in the application of 2.10.19(2)
    at the start of the endpoint argument on p. 491. *)
Theorem subgraph_core_endpoint_content_carrier : H (D `\` L) = 0%E.
Proof.
have hPhi : is_measure phi := @metric_scale_envelope_measure R X
  (@nonempty_metric_sets R X) (fun z => val z)
  (fun z => hausdorff_diameter_cost m (val z)) +oo%E
  (fun z => hausdorff_diameter_cost_nonnegative _ _).
have hMu := measure_restrict_is_measure hPhi D.
pose K i := @metric_closed_ball R X (0:R_n R n) i%:R.
pose Bad i := (K i `&` (D `\` L)).
have hBad i : H (Bad i) = 0%E.
  pose A := D `&` K i.
  have hNull := @subgraph_core_endpoint_content_null_away R X 0 m A (K i)
    (@euclidean_inner_closed_ball_compact R n 0 i%:R) (fun _ hx => hx.2).
  apply: (measure_null_subset hH _ hNull)=> x [hx [hDX hNot]].
  split; first by split.
  have hUp := (@metric_densities_nonnegative R X m (measure_restrict phi D) x
    hMu).2.
  have hZero : upper_metric_density m (measure_restrict phi D) x = 0%E.
    apply/eqP; rewrite eq_le hUp andbT leNgt; exact/negP.
  apply: (@metric_density_zero_iff_upper_zero R X m (measure_restrict phi A) x
    (measure_restrict_is_measure hPhi A)).1.
  apply: (@metric_restricted_density_zero_local_mono R X m phi A D x hPhi _
    ((@metric_density_zero_iff_upper_zero R X m (measure_restrict phi D) x
      hMu).2 hZero)).
  by exists 1; split; [exact: ltr01|move=> y _ [hy _]].
have hCover : (D `\` L) `<=` \bigcup_(i : nat) Bad i.
  move=> x hx.
  have hd : 0 <= mdist (0 : X) x := mdist_ge0 _ _.
  exists (Num.bound (mdist (0 : X) x)); [done|split; last exact hx].
  exact: ltW (archi_boundP hd).
have hN : H (\bigcup_(i : nat) Bad i) = 0%E :=
  @measure_null_countable_union R X [the choiceType of (nat : Type)] H hH setT
    Bad
    (countableP _) (fun i _ => hBad i).
exact: (@measure_null_subset R X H hH (D `\` L) _ hCover hN).
Qed.
End SubgraphCoreEndpointContentCarrier.
