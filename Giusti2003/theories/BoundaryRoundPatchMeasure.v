(** Giusti (2003), section 8.5 and Theorem 10.3. The flattened
    patch is open in the Euclidean metric and has finite measure. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm InnerNormTopologyAdapters InnerMetric HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP NormBoundedLinearTopology NormOpenDomainLaws
  EuclideanLebesgueDimensions EuclideanNormClosedBalls MetricClosedBalls
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureRestriction BorelRegularMeasureUP.
From Giusti2003 Require Import BoundaryChartZeroTraceTest.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryRoundPatchMeasure.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation T := (real_norm_metric_space GX).
Local Notation normal := (@coordinate_head R n).
Local Notation half := [set x : E | 0 < normal x].
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n.+1).
Local Notation hBorel := (@euclidean_lebesgue_borel_regular R n.+1).
Local Notation ball r := [set x : E | NX x < r].
Local Notation patch r := (half `&` ball r).

Lemma giusti_10_3_half_space_measurable : measure_measurable Leb half.
Proof.
apply: (@borel_regular_open_measurable R E Leb hBorel).
apply: (@inner_norm_openP R X _ hX half).2.
rewrite openE=> x hx.
exact: (@norm_domain_interior_neighbourhood R X NX GX half x).1
  (@giusti_8_5_flat_half_space_interior R n x hx).
Qed.

Lemma giusti_10_3_round_patch_interior r x :
  ball r x -> norm_domain_interior NX (ball r) x.
Proof.
move=> hx.
have eB : (ball r : set E) = [set y : E | NX (y-0) < r].
  apply: funext=> y.
  change ((is_true (NX y < r)) = (is_true (NX (y-0) < r))).
  by rewrite subr0.
rewrite eB; apply: (@norm_open_ball_domain_interior R X NX GX 0 r x).
by rewrite subr0.
Qed.

Lemma giusti_10_3_round_patch_measurable r : measure_measurable Leb (ball r).
Proof.
apply: (@borel_regular_open_measurable R E Leb hBorel).
apply: (@inner_norm_openP R X _ hX (ball r)).2.
rewrite openE=> x hx.
exact: (@norm_domain_interior_neighbourhood R X NX GX (ball r) x).1
  (@giusti_10_3_round_patch_interior r x hx).
Qed.

Theorem giusti_10_3_round_half_patch_measure r :
  0 < r ->
  (forall x, patch r x -> norm_domain_interior NX (patch r) x) /\
  measure_measurable Leb (patch r) /\
  exists mass : R, 0 <= mass /\ (measure_restrict Leb (patch r)) setT=mass%:E.
Proof.
move=> hr.
split.
- move=> x hx.
  have [d1 [h1 hY1]] := @giusti_8_5_flat_half_space_interior R n x hx.1.
  have [d2 [h2 hY2]] := @giusti_10_3_round_patch_interior r x hx.2.
  exists (Order.min d1 d2); split; first by rewrite lt_min h1 h2.
  by move=> y; rewrite lt_min=> /andP[hy1 hy2]; split; [exact: hY1 y hy1 | exact: hY2 y hy2].
split; first exact: (@measure_measurable_intersection R E Leb hLeb half (ball r)
  giusti_10_3_half_space_measurable (giusti_10_3_round_patch_measurable r)).
pose K := (metric_closed_ball (0:T) r : set E).
have hSub : patch r `<=` K.
  rewrite /K euclidean_norm_closed_ballE.
  by move=> x hx; change (NX (x-0) <= r); rewrite subr0; exact: ltW hx.2.
have hFin : (Leb K < +oo)%E.
  have h := @euclidean_norm_closed_ball_measure R n.+1 (0:T) r hr.
  by rewrite /K h; exact: ltry.
have h0 := @measure_nonnegative R E Leb hLeb (patch r).
have hf := le_lt_trans (measure_mono hLeb hSub) hFin.
have hFn : Leb (patch r) \is a fin_num by rewrite ge0_fin_numE.
exists (fine (Leb (patch r))); split; first by rewrite -lee_fin fineK.
by rewrite /measure_restrict setIT fineK.
Qed.
End BoundaryRoundPatchMeasure.
