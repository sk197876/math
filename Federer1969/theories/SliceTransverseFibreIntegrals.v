(** Federer (1969), 4.3.11, p. 449: the coordinate fibres use the
    actual inner integrals, including the prescribed transverse level.
    Fubini in 2.6.2(4), pp. 115–117, and bounded convergence in
    2.4.9, p. 85, give a summable family continuous there. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric EuclideanBlockCoordinates EuclideanBlockLinearMaps EuclideanLebesgueDimensions MeasureUP
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralUniqueness
  MeasureIntegralAlmostEquality MeasureSubsetIntegral SubsetIntegralAlmostAgreement
  SummableRealFunctionUP PartialFunctionBasic
  SliceIteratedHorizontalFubini SliceTransverseIntegralLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TransverseFibreIntegrals.
Variable R : realType.
Variables n k : nat.
Local Notation E d := (inner_metric_space (@euclidean_inner_productP R d)).
Local Notation Y := (E n).
Local Notation W := (E k).
Local Notation X := (E (n+k)).
Local Notation Leb d := (@euclidean_lebesgue_measure R d).
Local Notation join := (@euclidean_block_join R n k).
Local Notation p := (@euclidean_first_block R n k).
Variables (u : X -> R) (H : W -> R) (z : Y).
Local Notation F y := (fun w : W => u (join (y,w))).

(** Source for [slice_transverse_fibre_integrals]: the ordinary
    coordinate integrals in the last paragraph of Federer 4.3.11, p. 449. *)
Theorem slice_transverse_fibre_integrals :
  is_measure_summable (Leb (n+k)) (real_total_integrand u) ->
  (forall y : Y, is_measure_summable (Leb k) (real_total_integrand (F y))) ->
  is_measure_summable (Leb k) (real_total_integrand H) ->
  (forall y : Y, measure_almost_everywhere (Leb k) [set w | `|F y w| <= H w]) ->
  measure_almost_everywhere (Leb k) [set w | forall e : R, 0 < e -> exists r : R,
    0 < r /\ forall y : Y, mdist y z < r -> `|F y w-F z w| < e] ->
  exists J : Y -> R, is_measure_summable (Leb n) (real_total_integrand J) /\
    (forall y : Y, is_measure_integral (Leb k) (real_total_integrand (F y)) (J y)%:E) /\
    (forall e : R, 0 < e -> exists r : R, 0 < r /\
      forall y : Y, mdist z y < r -> `|J y-J z| < e) /\
    (forall (A : set Y) a, is_measure_subset_integral (Leb (n+k)) (p @^-1` A)
      (real_total_integrand u) a%:E ->
      is_measure_subset_integral (Leb n) A (real_total_integrand J) a%:E).
Proof.
move=> hU hF hH hBound hPoint.
have [J hJ] := choice hF.
have [J0 [hJ0 [hAe hFubini]]] := @slice_iterated_horizontal_fubini R n k u hU.
have hSame : measure_almost_equal (Leb n) (real_total_integrand J0) (real_total_integrand J).
  apply: (measure_almost_everywhere_mono (euclidean_lebesgue_is_measure R n) _ hAe)=> y hy.
  have hEq := EFin_inj (measure_integral_unique hy (hJ y)).
  exists (J y)%:E; by rewrite !real_total_integrand_graph hEq.
have hIntegrable := @measure_summable_almost_equal R Y (Leb n)
  (euclidean_lebesgue_is_measure R n) _ _ hJ0 hSame.
have hLimit := @slice_transverse_integral_limit R [the metricType R of Y] W (Leb k)
  (euclidean_lebesgue_is_measure R k) setT z Logic.I (fun y=>F y) J H hH
  (fun y _ => hJ y) (fun y _ => hBound y).
have hContinuity : measure_almost_everywhere (Leb k)
    [set w | forall e : R, 0 < e -> exists r : R, 0 < r /\
      forall y : Y, setT y -> mdist y z < r -> `|F y w-F z w| < e].
  apply: (measure_almost_everywhere_mono (euclidean_lebesgue_is_measure R k) _ hPoint).
  move=> w hw e he; have [r [hr hR]] := hw e he.
  exists r; split=> // y _; exact: hR.
exists J; split=> //; split=> //; split.
- move=> e he; have [r [hr hR]] := hLimit hContinuity e he.
  exists r; split=> // y hy; rewrite metric_sym in hy.
  exact: (hR y Logic.I hy).
- move=> A a hA.
  apply: (subset_integral_almost_agreement (euclidean_lebesgue_is_measure R n) _ (hFubini A a hA)).
  apply/measure_almost_everywhere_on_implication.
  apply: (measure_almost_everywhere_mono (euclidean_lebesgue_is_measure R n) _ hSame)=> y hy _.
  exact: hy.
Qed.
End TransverseFibreIntegrals.
