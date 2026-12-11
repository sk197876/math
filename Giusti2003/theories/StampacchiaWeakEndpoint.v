(** Giusti (2003), Theorem 2.14, (2.52), p. 67.
    A uniform q-moment bound for the partition operators gives the
    weak q estimate of the centered field by Lemma 2.3. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions MeasureUP RealNormUP NormMetric CompleteMetricUP
  VectorDaniellHypotheses MeasureIntegralUP MeasureVectorIntegralUP
  MeasurableFunctionUP PartialFunctionBasic SummableRealFunctionUP NonnegativeSum RealPower.
From Giusti2003 Require Import CalderonZygmundCubes JohnNirenbergCubes
  JohnNirenbergMeanField JohnNirenbergCubeTail JohnNirenbergCubesEstimate JohnNirenbergCellMeans.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakEndpoint.
Variables (R : realType) (n : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Variable q : R.
Hypothesis hq : 1 < q.

Theorem giusti_2_14_weak_endpoint_from_partition_moments :
  exists A : R, 0 < A /\
  forall (corner : R_n R n) (side : R) (hSide : 0 < side)
    (W : lmodType R) (N : W -> R) (hN : is_real_norm N) (u : E -> W),
    is_separable_normed_space hN -> is_complete_metric_space (real_norm_metric_space hN) ->
    is_measure_measurable_function Leb
      (partial_function_total (u : E -> real_norm_metric_space hN)) ->
    is_measure_summable Leb (real_total_integrand (fun x => N (u x))) ->
    let root := giusti_calderon_zygmund_domain corner side in
    let S := [the choiceType of (giusti_jn_cube root)] in
    let Q := @giusti_jn_cube_domain R n root in
    let r : S := exist _ (corner, side) (conj hSide (fun _ hx => hx)) in
    forall y : S -> W,
      (forall s, is_measure_vector_integral Leb
        (partial_function_total (giusti_jn_vector_cutoff (Q s) u : E -> real_norm_metric_space hN))
        (y s)) ->
      forall K : R, 0 <= K ->
      (forall F : {fset S},
        (forall i j x, i \in F -> j \in F -> Q i x -> Q j x -> i = j) ->
        \sum_(s <- F) @giusti_jn_cube_cost R n root W N u y q s <= real_power K q) ->
      forall sigma : R, 0 < sigma ->
        (@giusti_jn_tail R n root W N u y r sigma <= (A * real_power (K/sigma) q)%:E)%E.
Proof.
have [A [hA hJN]] := @giusti_2_3_john_nirenberg_cubes R n q hq.
exists A; split=> // corner side hSide W N hN u hSep hComplete hMeas hu root S Q r y hY K hK hFinite sigma hs.
have [z [hZ hBound]] := @hJN corner side hSide W N hN u hSep hComplete hMeas hu.
have e : y = z.
  apply: funext=> s.
  exact: (@measure_vector_integral_unique R E W N hN Leb _ _ _ (hY s) (hZ s)).
rewrite e in hFinite *.
apply: (@hBound K hK _ sigma hs)=> D hD hDisj hCover.
apply: nonnegative_sum_least=> F hF.
rewrite sumEFin lee_fin.
apply: hFinite=> i j x hi hj hx hy.
exact: (@hDisj i j x (hF i hi) (hF j hj) hx hy).
Qed.
End WeakEndpoint.
