(** Giusti (2003), Theorem 2.14, p. 67.
    Apply the first interpolation to the actual mean-oscillation steps
    and obtain a uniform q-moment bound over finite families of cubes. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions EuclideanLebesgueHaar MeasureUP MeasureAlmostUP MeasureAlmostBasic
  RealNormUP NormMetric CompleteMetricUP VectorDaniellHypotheses MeasureIntegralUP
  MeasureIntegralUniqueness MeasureIntegralGraphEquivalence MeasurableFunctionUP CountablyMeasurableUP
  PartialFunctionBasic SummableRealFunctionUP RealPower RealPowerContinuity ConjugateExponents
  RealMetricBackground.
From Giusti2003 Require Import JohnNirenbergCubes JohnNirenbergMeanField JohnNirenbergCubeTail
  MarcinkiewiczLevelSplit.
From Giusti2003 Require Import StampacchiaCubePartition StampacchiaPartitionInterpolation.
From Giusti2003 Require Import StampacchiaCubeMeans StampacchiaCubeOperator.
From Giusti2003 Require Import StampacchiaCubeAlmostEquality.
From Federer Require Import MeasureAlmostUP MeasureAlmostBasic.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OnCubes.
Variables (R : realType) (n : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Variable root : set E.
Local Notation S := [the choiceType of (giusti_jn_cube root)].
Local Notation Q := (@giusti_jn_cube_domain R n root).
Local Notation m := (@giusti_jn_cube_mass R n root).
Variables (X : choiceType) (V W : lmodType R).
Variables (NV : V -> R) (NW : W -> R).
Hypotheses (hNV : is_real_norm NV) (hNW : is_real_norm NW).
Hypotheses (hSep : is_separable_normed_space hNW)
  (hComplete : is_complete_metric_space (real_norm_metric_space hNW)).
Variable mu : set X -> \bar R.
Hypotheses (hMu : is_measure mu) (hMuCount : measure_countably_measurable mu setT).
Variable T : (X -> V) -> E -> W.
Local Notation y := (@giusti_2_14_cube_integral R n root W NW hNW).
Local Notation osc u := (@giusti_jn_oscillation R n root W NW (T u) (y (T u))).
Local Notation cst q u := (@giusti_jn_cube_cost R n root W NW (T u) (y (T u)) q).
Local Notation Meas u := (is_measure_measurable_function Leb
  (partial_function_total (T u : E -> real_norm_metric_space hNW))).
Local Notation Summable u := (is_measure_summable Leb (real_total_integrand (fun x => NW (T u x)))).
Local Notation IntV u q b := (is_measure_integral mu
  (real_total_integrand (fun x => real_power (NV (u x)) q)) b%:E).
Local Notation IntW u q l := (is_measure_integral Leb
  (real_total_integrand (fun x => real_power (NW (T u x)) q)) l%:E).
Variables s As Ainf : R.
Hypotheses (hs : 1 < s) (hAs : 0 < As) (hAi : 0 < Ainf).
Hypothesis hField : forall u, Meas u /\ Summable u.
Hypothesis hStrong : forall u b, IntV u s b ->
  exists l : R, IntW u s l /\ l <= real_power As s * b.
Hypothesis hBMO : forall u M, 0 <= M -> (forall x, NV (u x) <= M) ->
  forall a : S, osc u a / m a <= Ainf * M.

Definition giusti_2_14_cube_coefficient_ae q :=
  real_power (q/(q-s)) q^-1 * 2 * real_power (2*As) (s/q) * real_power Ainf ((q-s)/q).

Theorem giusti_2_14_uniform_cube_moment_ae u q b :
  s < q -> is_measure_measurable_function mu
    (partial_function_total (fun x => (NV (u x) : real_line_metric R))) ->
  (forall a : R, 0 < a -> measure_almost_everywhere Leb [set x : E |
    T u x = T (giusti_marcinkiewicz_upper NV u a) x + T (giusti_marcinkiewicz_lower NV u a) x]) ->
  IntV u q b ->
  forall F : {fset S}, (forall i j x, i \in F -> j \in F -> Q i x -> Q j x -> i = j) ->
    \sum_(a <- F) cst q u a <= real_power (giusti_2_14_cube_coefficient_ae q * real_power b q^-1) q.
Proof.
move=> hsq hU hLin hb F hD.
pose op v := @giusti_2_14_cube_operator R n root F W NW hNW (T v).
have hPos v := @giusti_2_14_cube_operator_nonnegative R n root F hD W NW hNW hSep hComplete
  (T v) (hField v).1 (hField v).2.
have hAbs v x : `|op v x| = op v x.
  by rewrite (ger0_norm (hPos v x)).
have hFirst v b0 : IntV v s b0 -> exists l : R,
    is_measure_integral Leb (real_total_integrand (fun x => real_power `|op v x| s)) l%:E /\
    l <= real_power (2*As) s * b0.
  move=> hb0.
  have [l [hL hLB]] := @hStrong v b0 hb0.
  have hY := @giusti_2_14_cube_integral_summable R n root W NW hNW hSep hComplete
    (T v) (hField v).1 (hField v).2.
  have hI := @giusti_2_14_cube_partition_moment R n root F hD W NW (T v) (y (T v)) s (lt_trans ltr01 hs).
  exists (\sum_(a <- F) cst s v a); split.
  - apply: (measure_integral_graph_equivalent _ hI)=> x z.
    rewrite !real_total_integrand_graph.
    change ((real_power (op v x) s)%:E = z <-> (real_power `|op v x| s)%:E = z).
    by rewrite (hAbs v x).
  pose t := finite_conjugate_exponent s.
  have hL0 := @giusti_2_14_cube_partition_strong R n root F hD W NW hNW hSep (T v)
    (hField v).1 (hField v).2 _ hY s t l hs (finite_conjugate_exponent_strict hs)
    (finite_conjugate_exponent_reciprocals hs) hL.
  apply: le_trans hL0 _.
  rewrite (@real_power_product R 2 As s (@ler0n R 2) (ltW hAs)) -mulrA.
  exact: (@ler_wpM2l R (real_power 2 s) (real_power_nonnegative _ _) _ _ hLB).
have hSecond v M : 0 <= M -> (forall x, NV (v x) <= M) ->
    measure_almost_everywhere Leb [set x | `|op v x| <= Ainf*M].
  move=> hM hV.
  apply: (measure_almost_everywhere_mono hLeb _ (measure_almost_everywhere_true hLeb))=> x _.
  rewrite /= (hAbs v).
  exact: (@giusti_2_14_cube_operator_bmo R n root F hD W NW hNW (T v) (Ainf*M)
    (mulr_ge0 (ltW hAi) hM) (@hBMO v M hM hV) x).
have hQuasi a : 0 < a -> measure_almost_everywhere Leb
    [set x | `|op u x| <= `|op (giusti_marcinkiewicz_upper NV u a) x| +
                    `|op (giusti_marcinkiewicz_lower NV u a) x|].
  move=> ha.
  pose up := giusti_marcinkiewicz_upper NV u a.
  pose lo := giusti_marcinkiewicz_lower NV u a.
  apply: (measure_almost_everywhere_mono hLeb _ (measure_almost_everywhere_true hLeb))=> x _.
  rewrite /= (hAbs u) (hAbs up) (hAbs lo).
  have h := @giusti_2_14_cube_operator_subadditive R n root F hD W NW hNW hSep hComplete
    (T up) (T lo) (hField up).1 (hField up).2 (hField lo).1 (hField lo).2.
  have e := @hLin a ha.
  have [hM hSum] := @giusti_2_14_field_almost_equal R n W NW hNW
    (T u) (fun x => T up x+T lo x) (hField u).1 (hField u).2 e.
  have eOp := @giusti_2_14_cube_operator_almost_equal R n root W NW hNW hSep hComplete
    (T u) (fun x => T up x+T lo x) (hField u).1 (hField u).2 e F.
  by rewrite /op eOp; exact: h hM hSum x.
have hO := @giusti_2_14_cube_operator_measurable R n root F hD W NW hNW hSep hComplete
  (T u) (hField u).1 (hField u).2.
have [l [hl [hI hBound]]] := @giusti_2_14_interpolate_partition R X E V NV hNV mu Leb hMu hLeb
  hMuCount (euclidean_lebesgue_countably_measurable R n) op s hs (2*As) Ainf
  (mulr_ge0 (@ler0n R 2) (ltW hAs)) hAi hFirst hSecond u q b hsq hU hO hQuasi hb.
have hq0 : 0 < q := lt_trans (lt_trans ltr01 hs) hsq.
have hI0 := @giusti_2_14_cube_partition_moment R n root F hD W NW (T u) (y (T u)) q hq0.
have hInt : is_measure_integral Leb (real_total_integrand (fun x => real_power (op u x) q)) l%:E.
  apply: (measure_integral_graph_equivalent _ hI)=> x z.
  rewrite !real_total_integrand_graph.
  change ((real_power `|op u x| q)%:E = z <-> (real_power (op u x) q)%:E = z).
  by rewrite (hAbs u x).
have he := EFin_inj (measure_integral_unique hI0 hInt).
rewrite he.
have hP := @real_power_monotone R _ _ q (real_power_nonnegative l q^-1) hBound hq0.
by rewrite real_power_inverse_power in hP.
Qed.
End OnCubes.
