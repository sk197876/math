(** Isakov (1987), Section 3, pp. 284–285. For the linear modulus,
    use the measurable exceptional sections of the Taylor error of
    order r+1. A common error coefficient and a common radius can be
    chosen on a set with arbitrarily small measure loss. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals ereal topology sequences.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanLebesgueDimensions EuclideanBallVolume SymmetricMultiIndices ProductSections MetricClosedBalls
  MeasureBasic MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureContinuityBelow MeasureCountableClosure
  MeasureFiniteClosure MeasureRestriction ExtendedRealOrderLimit
  ProductMeasure ProductMeasureRegularity PartialFunctionUP PartialFunctionBasic PartialContinuityUP
  MetricDensities PositiveRadiusLimits PositiveRadiusLimitBounds PositiveRadiusFiniteApproximation ExtendedRealBounds.
From Isakov1987 Require Import ApproximateJet CompactTaylorRemainder UniformGoodSetsMeasurable UniformTaylorGoodSet.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section UniformLinearRemainder.
Variables (R : realType) (n m r : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation LM := (@euclidean_lebesgue_is_measure R n).
Local Notation omega := (euclidean_unit_ball_volume R n).
Local Notation B t := (@metric_closed_ball R X (0%R:X) t).
Local Notation M := (symmetric_multi_index n).
Local Notation zero := (symmetric_multi_zero n).
Variables (A K D : set X) (f : M -> X -> Y).
Local Notation P := (@isakov_1_taylor_polynomial R n m r f zero).
Local Notation errors x b := ((A `\` [set x]) `&` [set y : X | b < N m (f zero y-P x y)/(N n (y-x))^+r.+1]).

Definition isakov_2_linear_exceptional_increments (b : R) : set (X * X) :=
  (@isakov_taylor_bad_increments R n m r K f r.+1 b) `|` (@isakov_1_outside_compact_increments R n K).
Local Notation S := isakov_2_linear_exceptional_increments.
Local Notation slice b x t := (product_vertical_section (S b) x `&` B t).
Local Notation ratio b x t := ((L (slice b x t)/(omega*t^+n)%:E)%E).

Theorem isakov_2_uniform_linear_remainder (eta : R) (cutoff : \bar R) :
  0 < eta -> closed K -> measure_measurable L D -> (cutoff < L D < +oo)%E ->
  D `<=` K -> K `<=` A ->
  (forall a, partial_function_continuous_on K (partial_function_total (f a))) ->
  (forall x, D x -> partial_function_graph (metric_density n (measure_restrict L (~` K))) x 0%E) ->
  measure_almost_everywhere_on L D [set x | exists b : R, 0 < b /\
    partial_function_graph (metric_density n (measure_restrict L (errors x b))) x 0%E] ->
  exists (F : set X) (b radius : R),
    [ /\ measure_measurable L F, F `<=` D, (cutoff < L F)%E, 0 < b /\ 0 < radius &
      forall x t, F x -> 0 < t -> t < radius -> (L (slice b x t) <= (eta*omega*t^+n)%:E)%E ].
Proof.
move=> eta0 closed_K measured_D /andP[large_D finite_D] D_K K_A continuous_f density_K density_error.
have measure_S b : measure_measurable (product_measure LM LM) (S b).
  apply: (@measure_measurable_union R [the choiceType of (X * X)%type] _ (@product_measure_is_measure R X X _ _ LM LM)).
  - exact: isakov_taylor_bad_increments_measurable closed_K continuous_f.
  - exact: isakov_1_outside_compact_increments_measurable closed_K.
have decreasing_bad b b' : b <= b' -> S b' `<=` S b.
  move=> le_b z [bad|outside]; last by right.
  left; have [Kx [Ky [nonzero error]]] := bad.
  split=> //; split=> //; split=> //.
  exact: le_lt_trans (@ler_wpM2r R _ (exprn_ge0 _ (inner_norm_nonnegative (@euclidean_inner_productP R n) z.2)) _ _ le_b) error.
have slice_mono b b' x t : b <= b' -> slice b' x t `<=` slice b x t.
  move=> le_b z [bad close]; split=> //.
  change (S b' (x,z)) in bad.
  change (S b (x,z)); exact: (@decreasing_bad b b' le_b (x,z) bad).
pose b j : R := j.+1%:R.
pose T j := @isakov_1_uniform_radius_set R n D (S (b j)) eta j.
have measurable j : measure_measurable L (T j).
  exact: (@isakov_1_uniform_radius_set_measurable R n D (S (b j)) eta j measured_D (measure_S (b j))).
have increasing i j : (i <= j)%N -> T i `<=` T j.
  move=> ij.
  have radius_IJ := @isakov_1_uniform_radius_set_increasing R n D (S (b i)) eta i j ij.
  move=> x Tx; have [Dx ok] := radius_IJ x Tx; split=> // t t0 small.
  apply: le_trans _ (ok t t0 small).
  have le_b : b i <= b j by rewrite /b ler_nat.
  exact: (@measure_mono R X L LM _ _ (@slice_mono (b i) (b j) x t le_b)).
pose joined := \bigcup_j T j.
have joined_D : joined `<=` D by move=> x [j _ [Dx _]].
have null_remainder : L (D `\` joined) = 0%E.
  apply: (measure_null_subset LM _ density_error)=> x [Dx not_joined]; split=> //.
  move=> [B0 [B0_pos density_B0]]; apply: not_joined.
  have density_slice : positive_radius_upper_limit (fun t => ratio B0 x t) = 0%E.
    apply: isakov_1_exceptional_increment_union_zero.
    - exact: (@isakov_bad_increments_zero_density R n m r K f r.+1 A x B0 K_A B0_pos density_B0).
    - exact: isakov_1_outside_compact_increments_zero_density (density_K x Dx).
  have ratio_upper : (positive_radius_upper_limit (fun t => ratio B0 x t) <= 0%:E)%E by rewrite density_slice.
  have [d [d0 good]] := @positive_radius_upper_finite_approximation R (fun t => ratio B0 x t) 0 eta ratio_upper eta0.
  pose j := maxn (Num.bound B0) (Num.bound d^-1).
  have B0_j : B0 < b j.
    apply: lt_le_trans (archi_boundP (ltW B0_pos)) _; rewrite /b ler_nat.
    exact: leq_trans (leq_maxl _ _) (leqnSn _).
  have inv0 : 0 < d^-1 by rewrite invr_gt0.
  have d_j : d^-1 < b j.
    apply: lt_le_trans (archi_boundP (ltW inv0)) _; rewrite /b ler_nat.
    exact: leq_trans (leq_maxr _ _) (leqnSn _).
  have inv_radius : (b j)^-1 < d.
    have j0 : 0 < b j by rewrite /b ltr0n.
    by rewrite -[d]invrK (@ltf_pV2 R _ _ j0 inv0).
  exists j=> //; split=> // t t0 tj.
  have denom := @metric_ball_density_denominator_positive R n t t0.
  have bound := good t (andb_true_intro (conj t0 (lt_trans tj inv_radius))).
  rewrite add0r inver (gt_eqF denom) lee_pdivrMr // -EFinM mulrA in bound.
  exact: le_trans (@measure_mono R X L LM _ _ (@slice_mono B0 (b j) x t (ltW B0_j))) bound.
have joined_measurable := @measure_measurable_sequence_union R X L LM T measurable.
have [_ converges] := @measure_continuity_below R X L LM T measurable increasing.
have joined_mass : L joined = L D.
  have split_D := joined_measurable D.
  by rewrite (setIidr joined_D) null_remainder adde0 in split_D.
have [j good] := converges.1 cutoff (ltac:(by rewrite joined_mass)).
exists (T j), (b j), ((b j)^-1); split=> //.
- by move=> x [].
- exact: (good j (leqnn j)).
- by split; rewrite /b ?invr_gt0 ltr0n.
- by move=> x t [Dx bound]; exact: bound.
Qed.

End UniformLinearRemainder.
