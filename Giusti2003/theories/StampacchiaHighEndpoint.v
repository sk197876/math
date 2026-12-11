(** Giusti (2003), Theorem 2.14, (2.52), p. 67.
    The partition moment bound gives a weak endpoint for the actual
    centred operator in the form required by Marcinkiewicz II. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions MeasureUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralComparison LatticeL1ApproximationLaws RealTotalCharacteristicBounds SummableRealArithmetic
  RealNormUP NormMetric CompleteMetricUP VectorDaniellHypotheses MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP RealPower.
From Giusti2003 Require Import CalderonZygmundCubes JohnNirenbergCubes JohnNirenbergMeanField
  JohnNirenbergCubeTail JohnNirenbergCellMeans MarcinkiewiczLevelSplit MarcinkiewiczOperatorBounds
  StampacchiaWeakEndpoint StampacchiaWeakNormalization.
From Giusti2003 Require Import StampacchiaCubeMeans.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HighEndpoint.
Variables (R : realType) (n : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Variables (corner : R_n R n) (side : R).
Hypothesis hSide : 0 < side.
Local Notation root := (giusti_calderon_zygmund_domain corner side).
Local Notation S := [the choiceType of (giusti_jn_cube root)].
Local Notation Q := (@giusti_jn_cube_domain R n root).
Definition giusti_2_14_root_cube : S := exist _ (corner, side) (conj hSide (fun _ hx => hx)).
Local Notation r := giusti_2_14_root_cube.
Variables (X : choiceType) (V W : lmodType R).
Variables (NV : V -> R) (NW : W -> R).
Hypothesis hNW : is_real_norm NW.
Hypotheses (hSep : is_separable_normed_space hNW)
  (hComplete : is_complete_metric_space (real_norm_metric_space hNW)).
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Variable T : (X -> V) -> E -> W.
Local Notation y := (@giusti_2_14_cube_integral R n root W NW hNW).
Local Notation cost q u := (@giusti_jn_cube_cost R n root W NW (T u) (y (T u)) q).
Local Notation IntV u q b := (is_measure_integral mu
  (real_total_integrand (fun x => real_power (NV (u x)) q)) b%:E).
Hypothesis hField : forall u, is_measure_measurable_function Leb
  (partial_function_total (T u : E -> real_norm_metric_space hNW)) /\
  is_measure_summable Leb (real_total_integrand (fun x => NW (T u x))).

Definition giusti_2_14_centered_operator u := @giusti_jn_centered R n root W (T u) (y (T u)) r.
Local Notation op := giusti_2_14_centered_operator.
Local Notation Weak := (@giusti_marcinkiewicz_weak_endpoint R X E V W NV NW mu Leb op).

Definition giusti_2_14_weak_cube_constant q (hq : 1 < q) : R :=
  proj1_sig (@cid R _ (@giusti_2_14_weak_endpoint_from_partition_moments R n q hq)).

Lemma giusti_2_14_weak_cube_constant_positive q hq :
  0 < @giusti_2_14_weak_cube_constant q hq.
Proof.
exact: (proj2_sig (@cid R _ (@giusti_2_14_weak_endpoint_from_partition_moments R n q hq))).1.
Qed.

Theorem giusti_2_14_high_weak_endpoint (q : R) (hq : 1 < q) (B : R) : 0 <= B ->
  (forall v b, IntV v q b -> forall F : {fset S},
    (forall i j x, i \in F -> j \in F -> Q i x -> Q j x -> i = j) ->
    \sum_(a <- F) cost q v a <= real_power (B * real_power b q^-1) q) ->
  Weak q (real_power (@giusti_2_14_weak_cube_constant q hq) q^-1 * B).
Proof.
move=> hB hMom v t b ht hb.
pose A := @giusti_2_14_weak_cube_constant q hq.
have [hA hJN] := proj2_sig (@cid R _ (@giusti_2_14_weak_endpoint_from_partition_moments R n q hq)).
have hq0 : 0 < q := lt_trans ltr01 hq.
have hb0 : 0 <= b.
  have h := @measure_integral_monotone R X mu hMu _ _ 0%E b%:E
    (real_total_zero_integral hMu) hb
    (@real_total_pointwise_order_almost R X mu hMu _ _ (fun x => real_power_nonnegative _ _)).
  by move: h; rewrite lee_fin.
pose K := B * real_power b q^-1.
have hK : 0 <= K := mulr_ge0 hB (real_power_nonnegative _ _).
have hY := @giusti_2_14_cube_integral_summable R n root W NW hNW hSep hComplete
  (T v) (hField v).1 (hField v).2.
have hTail := @hJN corner side hSide W NW hNW (T v) hSep hComplete (hField v).1 (hField v).2
  (y (T v)) hY K hK (@hMom v b hb) t ht.
have e : giusti_marcinkiewicz_superlevel NW op v t =
    [set x | root x /\ (t < NW (op v x))%R].
  apply/seteqP; split=> x; last by move=> [_ hx].
  move=> hx; split=> //.
  case: (pselect (root x))=> // hOut.
  exfalso; move: hx.
  rewrite /giusti_marcinkiewicz_superlevel /= /op /giusti_jn_centered /giusti_jn_vector_cutoff.
  change ((t < NW (if pselect (root x) then T v x - @giusti_jn_average R n root W (y (T v)) r else 0))%R -> False).
  case: (pselect (root x))=> hCase.
  - exact: False_ind _ (hOut hCase).
  by rewrite (real_seminorm_zero hNW.1) ltNge (ltW ht).
rewrite e -EFinM -(@giusti_2_14_weak_scale R q t A B b hq0 ht (ltW hA) hB hb0).
exact: hTail.
Qed.
End HighEndpoint.
