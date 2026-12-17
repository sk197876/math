(** Federer (1969), 4.3.11, p. 449: a continuous coordinate fibre
    integral gives the actual closed-ball limit of 4.3.1, p. 437. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions EuclideanBallVolume EuclideanClosedBallVolume MetricClosedBalls
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralBounds
  MeasureSubsetIntegral MeasureSubsetConstantIntegral MeasureDensityNullSets
  MeasureIntegralComparison MeasureIntegralGraphEquivalence
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension
  SummableRealFunctionUP RealSubsetFiniteScale MapSliceLimitExtension SliceIteratedScalarAverages.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceTransverseBallLimit.
Variable R : realType.
Variable n : nat.
Local Notation Y := (R_n R n).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation M := (real_norm_metric_space hNY).
Local Notation V r := (euclidean_unit_ball_volume R n * r^+n).
Local Notation B y r := (@metric_closed_ball R [the metricType R of M] y r).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation Rt := (@real_total_integrand R M).

(** Source for [slice_transverse_ball_limit]: the normalization on
    p. 437 of 4.3.1 applied to the coordinate integral on p. 449.
    The constant upper and lower bounds pass through the subset
    integral by 2.4.4(5), p. 82, and 2.4.10, p. 85. *)
Lemma slice_transverse_ball_limit (y : M) (J : M -> R) :
  is_measure_summable Leb (Rt J) ->
  (forall e : R, 0 < e -> exists s : R, 0 < s /\
    forall x, mdist y x < s -> `|J x-J y| < e) ->
  map_slice_radial_limit (@slice_iterated_scalar_ball_mean R n J y) (J y).
Proof.
move=> hJ hCont e he.
have he2 : 0 < e/2 by rewrite divr_gt0 // ltr0n.
have [s [hs hS]] := @hCont (e/2) he2.
exists s; split=> // r hr hR.
pose A := B y r.
pose C := @slice_iterated_subset_scalar_integral R M Leb A J.
have hMeas := @slice_iterated_ball_measurable R n y r.
have hInt := @slice_iterated_subset_scalar_integral_spec R M Leb hLeb A J hMeas hJ.
have hVol : 0 < V r := mulr_gt0 (euclidean_unit_ball_volumeE R n).2 (exprn_gt0 n hr).
have hV : Leb A = (V r)%:E := @euclidean_closed_ball_normalized_volume R n y r (ltW hr).
have hConst c : is_measure_subset_integral Leb A (Rt (fun _ => c)) (c*V r)%:E.
  have hOne := @measure_nonnegative_constant_subset_integral R M Leb A 1%E hLeb hMeas lee01.
  have hOne' : is_measure_subset_integral Leb A (Rt (fun _ => 1)) (V r)%:E.
    rewrite hV mul1e in hOne.
    apply: measure_integral_graph_equivalent _ hOne=> x z.
    case: (pselect (A x))=> hx; last by rewrite !partial_function_zero_extension_off.
    by rewrite !partial_function_zero_extension_on // real_total_integrand_graph.
  case: (eqVneq c 0)=> hc; last exact: (@real_subset_integral_multiply_finite_scale R M Leb hLeb A
    (fun _ => c) (fun _ => 1) (V r) c hc (fun _ _ => esym (mulr1 c)) hOne').
  rewrite hc mul0r.
  apply: measure_integral_graph_equivalent _ (measure_extended_zero_integral hLeb)=> x z.
  case: (pselect (A x))=> hx; last by rewrite partial_function_zero_extension_off.
  by rewrite partial_function_zero_extension_on // real_total_integrand_graph.
have hCmp (u v : M -> R) (a b : R) :
    is_measure_subset_integral Leb A (Rt u) a%:E ->
    is_measure_subset_integral Leb A (Rt v) b%:E ->
    (forall x, A x -> u x <= v x) -> a <= b.
  move=> hu hv hUV; rewrite -lee_fin; apply: (measure_integral_monotone hLeb hu hv).
  apply: (measure_almost_everywhere_mono hLeb _ (measure_almost_everywhere_true hLeb))=> x _.
  case: (pselect (A x))=> hx.
  - exists (u x)%:E,(v x)%:E; split.
    + by rewrite partial_function_zero_extension_on // real_total_integrand_graph.
    split; first by rewrite partial_function_zero_extension_on // real_total_integrand_graph.
    by rewrite lee_fin; exact: hUV.
  exists 0%E,0%E; split; first by rewrite partial_function_zero_extension_off.
  by split; first rewrite partial_function_zero_extension_off.
have hSmall x : A x -> (J y-e/2 <= J x) /\ (J x <= J y+e/2).
  move=> hx; change (is_true (mdist y x <= r)) in hx.
  have h := ltW (@hS x (le_lt_trans hx hR)).
  by move: h; rewrite ler_distl=> /andP.
have hlo : (J y-e/2)*V r <= C := @hCmp (fun _ => J y-e/2) J _ _
  (hConst (J y-e/2)) hInt (fun x hx => (hSmall x hx).1).
have hhi : C <= (J y+e/2)*V r := @hCmp J (fun _ => J y+e/2) _ _
  hInt (hConst (J y+e/2)) (fun x hx => (hSmall x hx).2).
change (`|C/V r-J y| < e).
have h : `|C/V r-J y| <= e/2.
  rewrite ler_distl; apply/andP; split.
  - by rewrite ler_pdivlMr.
  by rewrite ler_pdivrMr.
apply: le_lt_trans h _.
by rewrite ltr_pdivrMr ?ltr0n // mulr_natr ltrDl.
Qed.
End SliceTransverseBallLimit.
