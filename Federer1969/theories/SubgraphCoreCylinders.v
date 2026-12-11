(** Federer (1969), 4.5.9(5). A density-zero exceptional subset
    of the base has density zero after lifting it to a cylinder near
    a point in the subgraph ambient space. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric NormalTopSlab
  EuclideanBlockCoordinates EuclideanAdditiveGroup EuclideanLebesgueDimensions
  EuclideanLebesgueTranslation EuclideanCharacteristicTranslation
  EuclideanClosedBallVolume EuclideanNoncenteredVitali EuclideanBallVolume
  EuclideanPrefixCylinderBound
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureRestriction
  BorelRegularMeasureUP
  TopologicalBorel PartialFunctionUP MeasureSetDensity CenteredBallRelations
  CenteredDensityTransport MetricClosedBalls MetricDensities
  MetricDensityZeroPowerMass SubgraphShearLipschitz.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphCoreCylinders.
Variable R : realType.
Variable n : nat.
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R (n+1))).
Local Notation L k := (@euclidean_lebesgue_measure R k).
Local Notation p := (@normal_top_projection R n).
Local Notation V := (@centered_closed_ball_relation R [the metricType R of Z]).

(** Source for [subgraph_core_cylinder_density_zero]: the ball
    over an exceptional base set in the proof of 4.5.9(5).
    The vertical interval has length at most twice the ball radius. *)
Lemma subgraph_core_cylinder_density_zero (A : set X) (E : set Z)
    (a : X) (delta : R) :
  0 < delta -> measure_measurable (L n) E ->
  partial_function_graph (measure_set_density (L n) V E) (p a) 0%E ->
  (forall z, A z -> metric_closed_ball a delta z -> E (p z)) ->
  partial_function_graph (metric_density (n+1) (measure_restrict (L (n+1)) A)) a
    0%E.
Proof.
move=> hDelta hE hZero hContain.
apply: (@small_power_mass_metric_zero_density R [the metricType R of X]
  (n+1) (L (n+1)) A a (euclidean_lebesgue_is_measure R (n+1))).
move=> eps heps.
pose c := eps/2.
pose an := euclidean_unit_ball_volume R n.
have hc : 0 < c by rewrite /c divr_gt0 ?ltr0n.
have han : 0 < an := (euclidean_unit_ball_volumeE R n).2.
have hRatio : 0 < c/an by rewrite divr_gt0.
have hBalls b r : 0 < r ->
    (0 < L n (metric_closed_ball b r))%E /\
    L n (metric_closed_ball b r) \is a fin_num.
  move=> hr; split; first exact: euclidean_closed_ball_positive.
  by rewrite euclidean_closed_ball_normalized_volume ?fin_numE ?ltW.
have [d [hd hSmall]] := @centered_zero_density_small_mass R
  [the metricType R of Z] (L n) E (p a)
  (euclidean_lebesgue_is_measure R n) hBalls hZero (c/an) hRatio.
exists (Num.min d delta); split; first by rewrite lt_min hd hDelta.
move=> r /andP [hr hri].
have /andP [hrd hrD] : (r < d) && (r < delta) by move: hri; rewrite lt_min.
pose B := E `&` metric_closed_ball (p a : Z) r.
pose K := A `&` metric_closed_ball a r.
pose K0 := euclidean_translation (-a) @` K.
pose B0 := euclidean_translation (-p a) @` B.
have hB : measure_measurable (L n) B.
  apply: (measure_measurable_intersection (euclidean_lebesgue_is_measure R n)
    hE).
  apply: (borel_regular_borel_measurable (euclidean_lebesgue_is_measure R n)
    (euclidean_lebesgue_borel_regular R n)).
  apply: closed_borel_set; exact: metric_closed_ball_closed.
have hB0 := @characteristic_translation_image_measurable R n (-p a) B hB.
have hBVol : (L n B0 <= (c*r^+n)%:E)%E.
  rewrite /B0 /euclidean_translation euclidean_lebesgue_translation.
  have h := hSmall r hr hrd.
  rewrite (@euclidean_closed_ball_normalized_volume R n (p a) r (ltW hr))
    -EFinM mulrA (divfK (lt0r_neq0 han)) in h.
  exact: ltW h.
have hK0 : K0 `<=` metric_closed_ball (0 : X) r.
  move=> z [w [_ hw] <-].
  move: hw.
  by rewrite /metric_closed_ball /euclidean_translation /=
    !inner_metric_distanceE
    sub0r opprD opprK.
have hP z : K0 z -> B0 (@euclidean_block_split R n 1 z).1.
  move=> [w [hWA hWr] <-].
  have hEw : E (p w).
    apply: hContain hWA _.
    exact: le_trans hWr (ltW hrD).
  have hBall : metric_closed_ball (p a : Z) r (p w).
    change (is_true (mdist (p a : Z) (p w) <= r)).
    rewrite inner_metric_distanceE subgraph_projection_sub.
    apply: le_trans (subgraph_projection_norm (a-w)) _.
    by move: hWr; rewrite /metric_closed_ball /= inner_metric_distanceE.
  exists (p w); first exact: conj hEw hBall.
  change (euclidean_translation (-p a) (p w) = p (euclidean_translation (-a)
    w)).
  rewrite /euclidean_translation [(-p a) + p w]addrC [(-a) + w]addrC.
  exact: subgraph_projection_sub.
have h := @euclidean_prefix_cylinder_bound R n 1 K0 B0 c r (ltW hr)
  hB0 hBVol hK0 hP.
rewrite /K0 /euclidean_translation euclidean_lebesgue_translation in h.
move: h; rewrite expr1 /c divfK ?gt_eqF ?ltr0n //.
Qed.
End SubgraphCoreCylinders.
