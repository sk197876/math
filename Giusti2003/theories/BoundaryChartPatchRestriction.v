(** Giusti (2003), section 8.5, p. 284, and Theorem 10.3, p. 352.
    Restrict the physical Sobolev approximations to the portion of
    the original ball covered by the localised flat patch. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateSplit
  FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology InnerNormTopologyAdapters
  HilbertFormCompactness InnerProductUP RealNormUP NormMetric NormBoundedLinearTopology
  EuclideanLebesgueDimensions MeasureUP MeasureFiniteClosure MeasureRestriction MeasureIntegralUP
  MeasurableFunctionUP PartialFunctionBasic SummableRealFunctionUP ExtendedRealOrderLimit
  BorelRegularMeasureUP EuclideanDistributionMeasureContext.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryHalfBall BallBoundaryChartLipschitz
  BallBoundaryChartImage BoundaryChartZeroTraceTest BoundaryPatchMeanConvergence.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartPatchRestriction.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n.+1).
Local Notation normal := (@coordinate_head R n).
Local Notation half := [set x : E | 0 < normal x].
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation small := (@giusti_8_5_ball_chart_smaller_strip R n r).
Local Notation ball := [set x : E | `|x| < r].
Variable S : set E.
Hypotheses (hSM : measure_measurable Leb S) (hS : forall x, S x -> `|x| < r/2).
Local Notation P := (half `&` S).
Local Notation U := (chart @` P).

Lemma giusti_8_5_localised_patch_geometry :
  P `<=` small /\ U `<=` ball /\ measure_measurable Leb U.
Proof.
have hLocal x : S x -> small x /\ (`|chart x| < r) = (0 < normal x).
  move=> hx.
  pose z := @coordinate_tail R n x.
  pose t := normal x.
  have he : @euclidean_join R n (z,t) = x := @euclidean_splitK R n x.
  have hb : `|@euclidean_join R n (z,t)| < r/2 by rewrite he; exact: hS x hx.
  have ht := (@giusti_8_5_flat_half_ball_coordinates R n r z t hb).1.
  have hChart := @giusti_8_5_ball_boundary_chart_half_ball R n r hr z t hb.
  rewrite he in hChart.
  exact: (conj ht hChart).
have hP : P `<=` small by move=> x [_ hx]; exact: (hLocal x hx).1.
have hU : U `<=` ball.
  move=> y [x [hHalf hx] <-].
  by change (is_true (`|chart x| < r)); rewrite (hLocal x hx).2.
split=> //; split=> //.
have hOpen : @open XT half.
  rewrite openE=> x hx.
  exact: (@norm_domain_interior_neighbourhood R X _ GX half x).1
    (@giusti_8_5_flat_half_space_interior R n x hx).
have hHalfM : measure_measurable Leb half.
  apply: (@borel_regular_open_measurable R _ Leb (@euclidean_lebesgue_borel_regular R n.+1)).
  exact: (@inner_norm_openP R X _ hX half).2 hOpen.
have hPM : measure_measurable Leb P := measure_measurable_intersection hLeb hHalfM hSM.
exact: (@giusti_8_5_ball_chart_measurable_image R n r hr P hP hPM).1.
Qed.

Section Field.
Variable H : lmodType R.
Variable dot : H -> H -> R.
Hypothesis hDot : is_inner_product dot.
Local Notation NH := (inner_norm hDot).
Local Notation HT := (inner_metric_space hDot).
Local Notation nu := (measure_restrict Leb ball).
Local Notation rho := (measure_restrict Leb U).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Local Notation M gamma P := (is_measure_measurable_function gamma (partial_function_total (P : E -> HT))).
Local Notation SqH P := (fun x => (NH (P x))^+2).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).

Lemma giusti_10_3_chart_restrict_physical_approximation (Pj : nat -> X -> H) (a : nat -> R) :
  (forall j, M nu (Pj j) /\ I nu (SqH (Pj j)) (a j)) -> Lim a ->
  exists b : nat -> R,
    (forall j, M rho (Pj j) /\ I rho (SqH (Pj j)) (b j) /\ 0 <= b j <= a j) /\ Lim b.
Proof.
case: giusti_8_5_localised_patch_geometry=> _ [hU hUM].
exact: (@giusti_10_3_square_error_limit_restrict R E H dot hDot Leb hLeb ball U hU hUM Pj a).
Qed.
End Field.
End BoundaryChartPatchRestriction.
