(** Giusti (2003), Lemma 2.3, (2.28)–(2.29), pp. 58–61.
    The weak estimate for the actual vector field on the initial cube,
    with the constant uniform in the field and the cube. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions MeasureUP MeasureAlmostUP
  RealNormUP NormMetric CompleteMetricUP VectorDaniellHypotheses MeasureIntegralUP
  MeasureVectorIntegralUP MeasurableFunctionUP PartialFunctionBasic
  SummableRealFunctionUP NonnegativeSum RealPower RealPowerContinuity.
From Giusti2003 Require Import CalderonZygmundCubes JohnNirenbergWeakTail.
From Giusti2003 Require Import JohnNirenbergCubes JohnNirenbergMeanField
  JohnNirenbergCubeTail JohnNirenbergCoveringPartition JohnNirenbergPartitionExtension
  JohnNirenbergCubeBoundary JohnNirenbergPartitionBudget JohnNirenbergCellMeans.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CubesEstimate.
Variables (R : realType) (n : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Variable p : R.
Hypothesis hp : 1 < p.

Theorem giusti_2_3_john_nirenberg_cubes :
  exists A : R, 0 < A /\
  forall (corner : R_n R n) (side : R) (hSide : 0 < side)
    (W : lmodType R) (N : W -> R) (hN : is_real_norm N) (u : E -> W),
    is_separable_normed_space hN -> is_complete_metric_space (real_norm_metric_space hN) ->
    is_measure_measurable_function Leb
      (partial_function_total (u : E -> real_norm_metric_space hN)) ->
    is_measure_summable Leb (real_total_integrand (fun x => N (u x))) ->
    let root := giusti_calderon_zygmund_domain corner side in
    let S := giusti_jn_cube root in
    let Q := @giusti_jn_cube_domain R n root in
    let r : S := exist _ (corner, side) (conj hSide (fun _ hx => hx)) in
    exists y : S -> W,
      (forall s, is_measure_vector_integral Leb
        (partial_function_total (giusti_jn_vector_cutoff (Q s) u : E -> real_norm_metric_space hN))
        (y s)) /\
      forall K : R, 0 <= K ->
      (forall D : set S, countable D ->
        (forall i j x, D i -> D j -> Q i x -> Q j x -> i = j) ->
        measure_almost_everywhere Leb [set x | root x -> (\bigcup_(i in D) Q i) x] ->
        (nonnegative_sum D (fun s => (@giusti_jn_cube_cost R n root W N u y p s)%:E) <=
          (real_power K p)%:E)%E) ->
      forall sigma : R, 0 < sigma ->
        (@giusti_jn_tail R n root W N u y r sigma <= (A * real_power (K/sigma) p)%:E)%E.
Proof.
have hp0 : 0 < p := lt_trans ltr01 hp.
pose q := (1-p^-1)^-1.
have hPinv : 0 < p^-1 by rewrite invr_gt0.
have hPinv1 : p^-1 < 1 by rewrite invf_lt1 //.
have hD : 0 < 1-p^-1 by rewrite subr_gt0.
have hq : 1 < q by rewrite /q invf_gt1 // ltrBlDr ltrDl.
have hPQ : p^-1+q^-1 = 1 by rewrite /q invrK addrC subrK.
have [A [hA hUniform]] := @giusti_2_3_weak_tail_from_depth_bounds R p q hp0 hq hPQ n.
exists A; split=> // corner side hSide W N hN u hSep hComplete hMeas hU root S Q r.
have hY s : exists y : W, is_measure_vector_integral Leb
    (partial_function_total (giusti_jn_vector_cutoff (Q s) u : E -> real_norm_metric_space hN)) y.
  have [y [hy _]] := @giusti_2_3_vector_cell_integral R E W N hN Leb hLeb hSep hComplete
    (Q s) u (giusti_jn_cube_measure s).1 hMeas hU.
  by exists y.
have [y hy] := choice hY.
exists y; split=> // K hK hEstimate sigma hSig.
pose cost := @giusti_jn_cube_cost R n root W N u y p.
pose B := @giusti_jn_partition_budget R E [the eqType of S] Q cost.
pose K0 := @giusti_jn_partition_seminorm R E [the eqType of S] Q cost p (Q r).
have hBudget : (B root <= (real_power K p)%:E)%E.
  apply: (@giusti_2_3_bound_from_covering_partitions R E [the choiceType of S] Q cost root Leb
    (@giusti_jn_cube_nonempty R n root) (real_power K p)).
  - by move=> D hCount _ hDisj hCover; exact: hEstimate D hCount hDisj hCover.
  move=> s hs.
  exact: (@giusti_2_3_extend_cube_partition R n corner side hSide s hs.2).
have hRoot : (B root < +oo)%E := le_lt_trans hBudget (ltry _).
have hK0 : 0 <= K0 := @giusti_2_3_partition_seminorm_nonnegative R E [the eqType of S] Q cost p (Q r).
have hK0K : K0 <= K.
  have hPowEq := @giusti_2_3_partition_seminorm_power R E [the eqType of S] Q cost root p hp0 hRoot
    (Q r) (fun _ hx => hx).
  rewrite -(@real_power_order_embedding R K0 K p hK0 hK hp0) -lee_fin hPowEq.
  exact: hBudget.
pose m := @giusti_jn_cube_mass R n root r.
pose J := @giusti_jn_oscillation R n root W N u y r.
pose tail := @giusti_jn_tail R n root W N u y r.
have hTail := @hUniform m J K0 tail (@giusti_jn_cube_mass_positive R n root r)
  (@giusti_2_3_centered_nonnegative R n root W N hN hSep u hU y hy r) hK0
  (@giusti_2_3_cube_singleton R n root W N u y p hp0 hRoot r)
  (@giusti_2_3_centered_tail_markov R n root W N hN hSep u hU y hy r)
  (fun t _ => @giusti_2_3_centered_tail_size R n root W N u y r t)
  (fun k t => @giusti_2_3_cube_depth_bound R n root W N hN hSep u hU y hy p q hp0 hq hPQ hRoot k r t)
  sigma hSig.
apply: le_trans hTail _; rewrite lee_fin.
apply: (@ler_wpM2l R A (ltW hA)).
apply: (@real_power_monotone R _ _ p (divr_ge0 hK0 (ltW hSig)));
  last exact: hp0.
exact: (@ler_wpM2r R sigma^-1 ltac:(by rewrite invr_ge0 ltW) _ _ hK0K).
Qed.
End CubesEstimate.
