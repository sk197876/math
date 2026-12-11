(** Federer (1969), 4.1.30, p. 388:
    derive the actual chart data for the
    original locally Lipschitz map on almost every
    compact image piece. The three transfer displays
    then follow from the preceding exact pointwise
    exterior and Jacobian laws. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading SmoothCompactSet LipschitzUP LipschitzBasic
  CurrentLipschitzGlobalPlateau CurrentRectifiableFieldUP CurrentRectifiableFieldLocus
  RectifiableCompactChartsUP RectifiableCompactChartLaws RectifiableChartDensityDifferential
  RectifiableDifferentialChartUP RectifiableDifferentialChartOpenAgreement
  RectifiableCurrentChartTransfers MeasureUP MeasureAlmostUP MeasureAlmostBasic
  HausdorffMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_chart_transfers_almost]: all
    derivative premises for the three displays in
    4.1.30, p. 388, follow from the
    original field and local map. A global
    extension is chosen only inside the proof;
    every conclusion uses the original G and
    the exact original W, including degree zero. *)
Theorem current_rectifiable_chart_transfers_almost (R:realType)
    (h2:(1+1:R)!=0) m n nu lambda
    (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (C:set (R_n R m)) (psi:R_n R m->R_n R n)
    (G:R_n R n->R_n R nu):
  @is_current_rectifiable_field R h2 n m U K xi->
  1<lambda->@is_uniform_compact_rectifiable_chart R m n lambda C psi->
  psi @` C `<=` current_rectifiable_field_locus xi->
  @is_locally_metric_lipschitz R
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)))
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R nu))) U G->
  measure_almost_everywhere_on
    (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m)
    (psi @` C) [set w|@is_rectifiable_differential_chart_point R m n nu
      (current_rectifiable_field_locus xi) C psi G w].
Proof.
move=>hXi hLambda hChart hCW hLocal.
pose X:=R_n R n.
pose Y:=R_n R nu.
pose NX:=inner_norm (@euclidean_inner_productP R n).
pose NY:=inner_norm (@euclidean_inner_productP R nu).
pose hNX:=inner_norm_real_norm (@euclidean_inner_productP R n).
pose hNY:=inner_norm_real_norm (@euclidean_inner_productP R nu).
pose W:=current_rectifiable_field_locus xi.
pose H:=@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose hH:=@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
have[F [N [L [hN [hKN [_ [hAgree [hL [hBound _]]]]]]]]]:=
  @current_lipschitz_global_plateau_exists R n nu U hU K G hLocal.
have hFBound:@is_metric_lipschitz_bound R
    (inner_metric_space (@euclidean_inner_productP R n))
    (inner_metric_space (@euclidean_inner_productP R nu)) setT F L.
  split;first exact:ltW hL.
  by move=>x y _ _;change (NY (F x-F y)<=L*NX (x-y));exact:(@hBound x y).
have hF:=metric_lipschitz_of_bound hFBound.
have hWN:W `<=` N.
  move=>x hx;exact:(@hKN x (@current_rectifiable_locus_in_compact R h2 n m U K xi hXi x hx)).
have hOld:=@rectifiable_chart_density_differential R m n nu lambda W C psi F
  hLambda hChart hCW (@current_rectifiable_locus_measurable R h2 n m U K xi hXi)
  (current_rectifiable_field_rectifiable hXi).2 hF.
have hTransfer:=@rectifiable_differential_chart_open_agreement R m n nu W C psi F G N
  (metric_lipschitz_of_bound (rectifiable_chart_global_bound hChart)) hN hWN hAgree hCW.
apply:(measure_almost_everywhere_on_implication _ _ _).2.
apply:(measure_almost_everywhere_mono hH _
  ((measure_almost_everywhere_on_implication _ _ _).1 hOld))=>w hW hImage.
exact:(@hTransfer w (hW hImage).2).
Qed.
