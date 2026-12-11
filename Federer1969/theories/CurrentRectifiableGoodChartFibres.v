(** Federer (1969), 4.1.30, p. 388:
    actual compact-chart differential data hold at
    every original source point of almost
    every target fibre. Send the source-null
    chart remainder through the original compact-source
    Lipschitz bound, as in the preceding
    source-orientation and coarea-image argument. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import NormDifferentialUP
  RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading SmoothCompactSet LipschitzUP LipschitzBasic OpenLocalLipschitzCompact
  MeasureUP MeasureAlmostUP HausdorffMeasure RectifiableCompactChartsUP
  RectifiableDifferentialChartUP CurrentRectifiableFieldUP CurrentRectifiableFieldLocus
  CurrentRectifiableGoodChart HausdorffLipschitzSourceFibres.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_good_chart_full_fibres]:
    every-source-point qualification of the last
    formula in 4.1.30, p. 388.
    No point of the original full
    fibre is discarded by the conclusion. *)
Theorem current_rectifiable_good_chart_full_fibres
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
  let W:=current_rectifiable_field_locus xi in
  measure_almost_everywhere
    (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R nu)) m)
    [set y|forall x,W x->G x=y->
      exists (C:set (R_n R m)) (psi:R_n R m->R_n R n),
        @is_uniform_compact_rectifiable_chart R m n (2:R) C psi /\
        @is_rectifiable_differential_chart_point R m n nu W C psi G x].
Proof.
move=>hXi hLocal W.
pose X:=R_n R n.
pose Y:=R_n R nu.
pose NX:=inner_norm (@euclidean_inner_productP R n).
pose NY:=inner_norm (@euclidean_inner_productP R nu).
pose hNX:=inner_norm_real_norm (@euclidean_inner_productP R n).
pose hNY:=inner_norm_real_norm (@euclidean_inner_productP R nu).
have hGood:=@current_rectifiable_good_chart_almost R h2 n nu m U hU K xi G hXi hLocal.
have[L [hL hBound]]:=@norm_open_local_lipschitz_compact R X Y NX NY hNX hNY U G
  (smooth_compact_carrier K) hU hLocal (smooth_compact_is_compact K)
  (smooth_compact_in_domain K).
have hRestricted:@is_metric_lipschitz R
    (inner_metric_space (@euclidean_inner_productP R n))
    (inner_metric_space (@euclidean_inner_productP R nu)) W G.
  exists L;split;first exact:hL.
  exact:(@metric_lipschitz_bound_restrict R
    (inner_metric_space (@euclidean_inner_productP R n))
    (inner_metric_space (@euclidean_inner_productP R nu)) (smooth_compact_carrier K) W G L
    (@current_rectifiable_locus_in_compact R h2 n m U K xi hXi) hBound).
exact:(@hausdorff_lipschitz_source_almost_full_fibres R
  (inner_metric_space (@euclidean_inner_productP R n))
  (inner_metric_space (@euclidean_inner_productP R nu)) m W G _ hRestricted hGood).
Qed.
