(** Federer (1969), 4.1.30, p. 388:
    the original compact charts of 3.2.18
    carry genuine differential data for the
    original local map almost everywhere on W.
    The countable cover and its null
    remainder are retained. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import NormDifferentialUP
  RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading SmoothCompactSet LipschitzUP MeasureUP MeasureAlmostUP
  MeasureAlmostBasic MeasureAlmostOnCover HausdorffMeasure RectifiableCompactChartsUP
  RectifiableCompactCharts RectifiableDifferentialChartUP
  CurrentRectifiableFieldUP CurrentRectifiableFieldLocus
  CurrentRectifiableChartTransfersAlmost.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_good_chart_almost]: passage from
    the three printed identities on each
    compact chart to almost every point
    of W in 4.1.30, p. 388.
    The original locally Lipschitz map remains
    unchanged; no derivative or global bound
    is assumed as additional data. *)
Theorem current_rectifiable_good_chart_almost
    (R:realType) (h2:(1+1:R)!=0) n nu m
    (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (G:R_n R n->R_n R nu):
  @is_current_rectifiable_field R h2 n m U K xi->
  @is_locally_metric_lipschitz R
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)))
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R nu))) U G->
  measure_almost_everywhere_on
    (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m)
    (current_rectifiable_field_locus xi) [set w|
      exists (C:set (R_n R m)) (psi:R_n R m->R_n R n),
        @is_uniform_compact_rectifiable_chart R m n (2:R) C psi /\
        @is_rectifiable_differential_chart_point R m n nu
          (current_rectifiable_field_locus xi) C psi G w].
Proof.
move=>hXi hLocal.
pose X:=inner_metric_space (@euclidean_inner_productP R n).
pose W:=current_rectifiable_field_locus xi.
pose H:=@hausdorff_measure R X m.
pose hH:=@hausdorff_measure_is_measure R X m.
have hTwo:1<(2:R) by rewrite ltr1n.
have[C [psi hCover]]:=@federer_3_2_18 R m n (2:R) W
  (current_rectifiable_field_rectifiable hXi)
  (@current_rectifiable_locus_measurable R h2 n m U K xi hXi) hTwo.
pose P:=[set w|exists (A:set (R_n R m)) (f:R_n R m->R_n R n),
  @is_uniform_compact_rectifiable_chart R m n (2:R) A f /\
  @is_rectifiable_differential_chart_point R m n nu W A f G w].
apply:(@measure_almost_on_countable_cover R X nat H W setT
  (fun i=>psi i @` C i) P hH (countableP _) hCover.2.2).
move=>i _.
have hPoint:=@current_rectifiable_chart_transfers_almost R h2 m n nu
  (2:R) U hU K xi (C i) (psi i) G hXi hTwo
    (hCover.1 i).1 (hCover.1 i).2 hLocal.
apply:(measure_almost_everywhere_on_implication _ _ _).2.
apply:(measure_almost_everywhere_mono hH _
  ((measure_almost_everywhere_on_implication _ _ _).1 hPoint))=>w hAt hImage.
exists (C i),(psi i);split;first exact:(hCover.1 i).1.
exact:hAt hImage.
Qed.
