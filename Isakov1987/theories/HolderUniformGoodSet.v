(** Isakov (1987), proof of Theorem 2, pp. 284–285. Select one
    bound for the Hölder Taylor quotient and one radius on a
    measurable set with an arbitrarily small measure loss. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology normedtype sequences.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanLebesgueDimensions EuclideanBallVolume RealMetricBackground RealPower RealPowerContinuity
  MetricClosedBalls MetricDensities ProductMeasure ProductSections MeasureUP MeasureBasic MeasureFiniteClosure MeasureContinuityBelow
  MeasureSplit MeasureRestriction PartialFunctionUP PartialContinuityUP PartialFunctionBasic
  SymmetricMultiIndices PositiveRadiusLimits PositiveRadiusFiniteApproximation MetricDensityNumericalBounds.
From Isakov1987 Require Import ApproximateJet CompactTaylorRemainder UniformGoodSetsMeasurable UniformTaylorGoodSet
  HolderIncrementDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolderUniformGoodSet.
Variables (R : realType) (n m r : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation LM := (@euclidean_lebesgue_is_measure R n).
Local Notation omega := (@euclidean_unit_ball_volume R n).
Local Notation B t := (@metric_closed_ball R X (0%R:X) t).
Local Notation M := (symmetric_multi_index n).
Local Notation zero := (symmetric_multi_zero n).
Variables (A K D : set X) (f : M -> X -> Y) (alpha : R).
Local Notation T := (@isakov_1_taylor_polynomial R n m r f zero).
Local Notation gauge b := (fun t : R => b*(t^+r*real_power `|t| alpha)).
Local Notation excess b := (@isakov_taylor_bad_increments_for_gauge R n m r K f (gauge b)).
Local Notation outside := (@isakov_1_outside_compact_increments R n K).
Local Notation exception b := (excess b `|` outside).
Local Notation ratio b x t := ((L (product_vertical_section (exception b) x `&` B t)/(omega*t^+n)%:E)%E).
Local Notation T_bad b x := ((A `\` [set x]) `&` [set y : X | (gauge b (N n (y-x)) < N m (f zero y-T x y))%R]).

Theorem isakov_2_uniform_holder_good_set (eta : R) (mass_cutoff : \bar R) :
  0 < alpha -> 0 < eta -> closed K -> measure_measurable L D -> (mass_cutoff < L D < +oo)%E ->
  D `<=` K -> K `<=` A ->
  (forall a, partial_function_continuous_on K (partial_function_total (f a))) ->
  (forall x, D x -> partial_function_graph (metric_density n (measure_restrict L (~` K))) x 0%E) ->
  (forall x, D x -> exists b, 0 < b /\
    partial_function_graph (metric_density n (measure_restrict L (T_bad b x))) x 0%E) ->
  exists (F : set X) (b delta : R),
    measure_measurable L F /\ F `<=` D /\ (mass_cutoff < L F)%E /\ 0 < b /\ 0 < delta /\
    forall x t, F x -> 0 < t < delta ->
      (L (product_vertical_section (exception b) x `&` B t) <= (eta*omega*t^+n)%:E)%E.
Proof.
move=> alpha0 eta0 closed_K measured_D /andP[large_D _] D_K K_A continuous_f density_K density_T.
have continuous_power j : continuous (fun t : R^o => (t^+j : R^o)).
  elim: j=> [|j ih].
  - under eq_fun do rewrite expr0; exact: cst_continuous.
  - have -> : (fun t : R^o => (t^+j.+1 : R^o)) = (fun t : R^o => t*t^+j)
      by apply: funext=> t; rewrite exprS.
    move=> t; have identity : {for t, continuous (@id R^o)} by [].
    exact: (@continuousM R R^o _ _ t identity (ih t)).
have continuous_alpha : continuous (fun t : R^o => (real_power `|t| alpha : R^o)).
  exact: (@real_power_continuous_comp R R^o (fun t : R^o => `|t|) alpha
    (@norm_continuous R R^o) (fun t => normr_ge0 t) alpha0).
have continuous_gauge b : continuous (gauge b : R^o -> R^o).
  move=> t; exact: cvgM (cvg_cst b) (cvgM (continuous_power r t) (continuous_alpha t)).
have measurable_exception b : measure_measurable (product_measure LM LM) (exception b).
  apply: (@measure_measurable_union R [the choiceType of (X * X)%type] _
    (@product_measure_is_measure R X X _ _ LM LM)).
  - exact: isakov_taylor_bad_increments_for_gauge_measurable (continuous_gauge b) closed_K continuous_f.
  exact: isakov_1_outside_compact_increments_measurable closed_K.
have zero_ratio x b : D x ->
    partial_function_graph (metric_density n (measure_restrict L (T_bad b x))) x 0%E ->
    positive_radius_upper_limit (fun t => ratio b x t) = 0%E.
  move=> Dx zero_T.
  apply: isakov_1_exceptional_increment_union_zero.
  - exact: (@isakov_bad_increments_for_gauge_zero_density R n m r K f (gauge b) A x K_A zero_T).
  exact: isakov_1_outside_compact_increments_zero_density (density_K x Dx).
have monotone b c : b <= c -> exception c `<=` exception b.
  move=> bc z [inside|off]; last by right.
  left.
  have [Kx [Ky [different large]]] := inside.
  split; first exact Kx.
  split; first exact Ky.
  split; first exact different.
  have t0 := inner_norm_nonnegative (@euclidean_inner_productP R n) z.2.
  have gauge0 := mulr_ge0 (exprn_ge0 r t0) (real_power_nonnegative `|N n z.2| alpha).
  exact: le_lt_trans (ler_wpM2r gauge0 bc) large.
pose threshold (j : nat) := (j.+1%:R : R).
pose good b j := @isakov_1_uniform_radius_set R n D (exception b) eta j.
pose F j := good (threshold j) j.
have F_measured j : measure_measurable L (F j).
  exact: isakov_1_uniform_radius_set_measurable measured_D (measurable_exception (threshold j)).
have lift b c j k : b <= c -> (j <= k)%N -> good b j `<=` good c k.
  move=> bc jk x bx.
  have [Dx estimate] := @isakov_1_uniform_radius_set_increasing R n D (exception b) eta j k jk x bx.
  split; first exact Dx.
  move=> t t0 near.
  apply: le_trans _ (estimate t t0 near).
  apply: (@measure_mono R X L LM).
  move=> z [bad close]; split; last exact close.
  change ((exception b) (x,z)).
  change ((exception c) (x,z)) in bad.
  exact: (@monotone b c bc (x,z) bad).
have F_increasing j k : (j <= k)%N -> F j `<=` F k.
  move=> jk.
  have bc : threshold j <= threshold k by rewrite /threshold ler_nat.
  exact: (@lift (threshold j) (threshold k) j k bc jk).
have F_union : \bigcup_j F j = D.
  apply/seteqP; split=> x; first by move=> [j _ [Dx _]].
  move=> Dx.
  have [b [b0 zero_T]] := density_T x Dx.
  (* Exhaustion of the radii holds at this point for its chosen b. *)
  have same := zero_ratio x b Dx zero_T.
  have [delta [delta0 upper]] := @positive_radius_upper_finite_approximation R (fun t => ratio b x t) 0 eta
    (ltac:(by rewrite same)) eta0.
  pose j := maxn (Num.bound b) (Num.bound delta^-1).
  have b_j : b <= threshold j.
    apply: le_trans (ltW (archi_boundP (ltW b0))) _.
    by rewrite /threshold ler_nat; exact: leq_trans (leq_maxl _ _) (leqnSn _).
  have inv0 : 0 < delta^-1 by rewrite invr_gt0.
  have d_j : (threshold j)^-1 < delta.
    have threshold0 : 0 < threshold j by rewrite /threshold ltr0n.
    rewrite -[delta]invrK (@ltf_pV2 R _ _ threshold0 inv0).
    apply: lt_le_trans (archi_boundP (ltW inv0)) _.
    by rewrite /threshold ler_nat; exact: leq_trans (leq_maxr _ _) (leqnSn _).
  exists j=> //.
  apply: (@lift b (threshold j) j j b_j (leqnn _)).
  split; first exact Dx.
  move=> t t0 t_small.
  have mass := upper t (andb_true_intro (conj t0 (lt_trans t_small d_j))).
  have positive := @metric_ball_density_denominator_positive R n t t0.
  have ratio_cap : (ratio b x t <= eta%:E)%E by move: mass; rewrite add0r.
  by move: ratio_cap; rewrite inver (gt_eqF positive) lee_pdivrMr // -EFinM mulrA.
have converges := (@measure_continuity_below R X L LM _ F_measured F_increasing).2.
rewrite F_union in converges.
have [j good_j] := converges.1 _ large_D.
have b0 : 0 < threshold j by rewrite /threshold ltr0n.
exists (F j),(threshold j),(threshold j)^-1.
split; first exact: F_measured j.
split; first by move=> x [Dx _].
split; first exact: good_j j (leqnn j).
split; first exact b0.
split; first by rewrite invr_gt0.
by move=> x t [Dx cap] /andP[t0 near]; exact: cap t t0 near.
Qed.

End HolderUniformGoodSet.
