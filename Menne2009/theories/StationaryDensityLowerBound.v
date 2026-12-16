(** Menne (2009), proof of 2.6 by the variant of Allard's
    8.4, pp. 256–257. For the stationary limit, choose
    points of density at least one arbitrarily close to
    the centre in its support. Apply Allard 5.1(2) at
    those points and compare the concentric balls. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanClosedBallCompact EuclideanBallVolume MetricClosedBalls CoveringFamilyUP
  MetricSubsetBackground MetricDensities MeasureUP MeasureBasic MeasureSupport
  MeasureSupportLaws MeasureAlmostUP MeasureAlmostBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardLocalWeightRegularity AllardCompactnessStatement
  AllardMonotonicityLemma.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StationaryDensityLowerBound.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n k U V).
Local Notation eta := (@allard_local_total_first_variation R n k U V).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Local Notation high := [set x : X | (1 <= lower_metric_density k mu x)%E].

Theorem menne2009_2_6_stationary_mass (a : X) (r : R) :
  open U -> allard_local_varifold V -> eta U = 0%E ->
  measure_almost_everywhere_on mu U high -> measure_support mu a ->
  0 < r -> metric_open_ball a r `<=` U ->
  ((alpha*r^+k)%:E <= mu (metric_open_ball a r))%E.
Proof.
move=> open_U is_V stationary almost centre r0 ball_U.
have measure_mu := allard_local_weight_is_measure is_V.
have measure_eta := allard_local_total_first_variation_is_measure is_V.
have alpha_pos := (euclidean_unit_ball_volumeE R k).2.
have finite_eta C : compact C -> C `<=` U -> (eta C < +oo)%E.
  move=> _ inside; apply: le_lt_trans (measure_mono measure_eta inside) _.
  by rewrite stationary lt0y.
have small_mass t : 0 < t < r -> ((alpha*t^+k)%:E <= mu (metric_open_ball a r))%E.
  move=> /andP [t0 tr].
  pose e := (r-t)/2.
  have e0 : 0 < e by rewrite /e divr_gt0 ?subr_gt0 ?ltr0n.
  have er : e < r by rewrite /e; lra.
  pose O := metric_open_ball a e.
  have aO : O a by rewrite /O /metric_open_ball /= mdistxx.
  have open_O := @metric_open_ball_open R X a e.
  have positive :=
    (measure_support_positive_neighborhood measure_mu (measure_support_specification mu) a).1 centre O open_O aO.
  have [y [yO high_y]] : exists y, O y /\ high y.
    apply: contrapT=> none.
    have null : mu O = 0%E.
      apply: (measure_null_subset measure_mu _ almost)=> y near_y; split.
      - exact: ball_U y (lt_trans near_y er).
      - by move=> Hy; apply: none; exists y.
    by move: positive; rewrite null ltxx.
  have inside : metric_closed_ball y t `<=` metric_open_ball a r.
    move=> x near_x; apply: le_lt_trans (metric_triangle a y x) _.
    have d1 : mdist a y < e := yO.
    have d2 : mdist y x <= t := near_x.
    change (is_true (mdist a y+mdist y x < r)); rewrite /e in d1; lra.
  have ball_y := subset_trans inside ball_U.
  have [_ [c [density estimate]]] :=
    @allard_5_1_2_monotonicity R n k U V y t open_U is_V stationary t0 ball_y.
  have [_ density_value] := (@metric_density_graph R X k mu y c%:E).1 density.
  have c1 : 1 <= c.
    have h : (1 <= lower_metric_density k mu y)%E := high_y.
    by move: h; rewrite density_value lee_fin.
  have nonneg := measure_nonnegative measure_mu (metric_closed_ball y t).
  have finite : mu (metric_closed_ball y t) \is a fin_num.
    rewrite (ge0_fin_numE nonneg).
    exact: allard_local_weight_compact_finite open_U is_V finite_eta
      (@euclidean_closed_metric_ball_compact R n y t) ball_y.
  have pow0 : 0 < t^+k by rewrite exprn_gt0.
  have h := le_trans (ler_wpM2l (ltW alpha_pos) c1) (estimate t t0 (lexx t)).
  apply: le_trans _ (measure_mono measure_mu inside).
  rewrite -(fineK finite) lee_fin.
  by rewrite -ler_pdivlMr //; move: h; rewrite mulr1 mulrC.
case fin : (mu (metric_open_ball a r))=> [b| |]; last first.
- by move: (measure_nonnegative measure_mu (metric_open_ball a r)); rewrite fin leeNy_eq.
- by rewrite leey.
rewrite lee_fin.
have r_half0 : 0 < r/2 by rewrite divr_gt0 ?ltr0n.
have r_half : r/2 < r by rewrite ltr_pdivrMr ?ltr0n // -[r in ltLHS]mulr1 ltr_pM2l ?ltr1n.
apply: (@allard_power_left_limit R alpha b (r/2) r k (ltW alpha_pos) r_half0 r_half)=> t ht tr.
by move: (small_mass t (ltac:(by rewrite (lt_le_trans r_half0 ht) tr))); rewrite fin lee_fin.
Qed.

End StationaryDensityLowerBound.
