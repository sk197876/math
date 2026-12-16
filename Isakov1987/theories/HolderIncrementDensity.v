(** Isakov (1987), proof of Theorem 2, pp. 284–285. Transfer
    the density-zero exceptional set from the two input points
    to one point and its increment, for the Taylor remainder
    with a prescribed gauge. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals ereal topology normedtype sequences.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology
  EuclideanCoordinateTopology EuclideanLebesgueDimensions EuclideanLebesgueHaar EuclideanLebesgueRegularity
  TopologicalProductMaps TopologicalBorel BorelFamilyBasic BorelRegularMeasureUP ContinuousBorelPreimages
  ContinuousClosedPieceBorel CountableBorelProduct MeasureUP ProductMeasure ProductMeasureRegularity
  ProductBorelRegularity
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages PartialContinuityUP PartialContinuityTotal SymmetricMultiIndices
  SymmetricDividedMonomials ProductSections EuclideanLebesgueTranslation MetricClosedBalls
  EuclideanBallVolume MetricDensities MeasureRestriction MeasureBasic PositiveRadiusLimits
  PositiveRadiusLimitBounds ExtendedRealBounds.
From Isakov1987 Require Import ApproximateJet CompactTaylorRemainder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section HolderIncrementDensity.
Variables (R : realType) (n m r : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation LM := (euclidean_lebesgue_is_measure R n).
Local Notation M := (symmetric_multi_index n).
Local Notation zero_index := ([ffun _ : 'I_n => 0%N]).
Local Notation T := (@isakov_1_taylor_polynomial R n m r).
Variables (K : set X) (f : M -> X -> Y).

Theorem isakov_bad_increments_for_gauge_zero_density (g : R -> R) (A : set X) (x : X) :
  K `<=` A ->
  partial_function_graph (metric_density n (measure_restrict (@euclidean_lebesgue_measure R n)
    ((A `\` [set x]) `&` [set y : X | g (N n (y-x)) < N m (f zero_index y-T f zero_index x y)]))) x 0%E ->
  positive_radius_upper_limit (fun s =>
    ((@euclidean_lebesgue_measure R n (product_vertical_section (@isakov_taylor_bad_increments_for_gauge R n m r K f g) x `&`
      metric_closed_ball (0%R:X) s))/(euclidean_unit_ball_volume R n*s^+n)%:E)%E) = 0%E.
Proof.
move=> K_A /metric_density_graph [zero _].
pose L := @euclidean_lebesgue_measure R n.
pose bad := (A `\` [set x]) `&` [set y : X | g (N n (y-x)) < N m (f zero_index y-T f zero_index x y)].
pose U s := product_vertical_section (@isakov_taylor_bad_increments_for_gauge R n m r K f g) x `&` metric_closed_ball (0%R:X) s.
pose ratio s := (L (U s)/(euclidean_unit_ball_volume R n*s^+n)%:E)%E.
have ratio_le s : 0 < s -> (ratio s <= metric_ball_density n (measure_restrict L bad) x s)%E.
  move=> s0.
  have translated : [set x+z | z in U s] `<=` bad `&` metric_closed_ball x s.
    move=> y [z inside <-].
    have [bad_z small] := inside.
    change (@isakov_taylor_bad_increments_for_gauge R n m r K f g (x,z)) in bad_z.
    have [_ [Kxz [not_zero err]]] := bad_z.
    have diff : x+z-x = z by rewrite (addrC x z) addrK.
    split.
    - split; first split.
      + exact: K_A _ Kxz.
      + move=> equal; apply: not_zero; by rewrite -diff equal subrr.
      + by rewrite /mkset diff.
    - by move: small; rewrite /metric_closed_ball /mkset !inner_metric_distanceE opprD addrA subrr !add0r.
  rewrite /ratio /metric_ball_density /measure_restrict.
  apply: lee_wpmul2r; first by rewrite inver (gt_eqF (@metric_ball_density_denominator_positive R n s s0))
    lee_fin invr_ge0 (ltW (@metric_ball_density_denominator_positive R n s s0)).
  have comparison := @measure_mono R X L LM _ _ translated.
  rewrite /L (euclidean_lebesgue_translation x (U s)) in comparison.
  exact: comparison.
apply/le_anti/andP; split.
- rewrite -zero /upper_metric_density.
  apply: extended_real_inf_greatest=> _ [s [s0 ->]].
  apply: le_trans (positive_radius_upper_le_level ratio s0) _.
  apply: extended_real_sup_least=> _ [t [range ->]].
  apply: le_trans (ratio_le t (andP range).1) _.
  by apply: extended_real_sup_upper; exists t.
- apply: le_trans _ (positive_radius_limits_ordered ratio).
  apply: positive_radius_lower_nonnegative=> s s0.
  rewrite /ratio inver (gt_eqF (@metric_ball_density_denominator_positive R n s s0)).
  apply: mule_ge0; first exact: (@measure_nonnegative R X L LM).
  by rewrite lee_fin invr_ge0 (ltW (@metric_ball_density_denominator_positive R n s s0)).
Qed.

End HolderIncrementDensity.
