(** Federer (1969), 4.1.30, p. 388:
    apply the preceding complete rectifiable coarea
    theorem, 3.2.22, pp. 258–260, to
    the exact original partial map g=G restricted
    to W and target G(W). Both carrier
    hypotheses and the finite source Lipschitz bound
    are derived from the original field and local map. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading SmoothCompactSet LipschitzUP LipschitzBasic
  OpenLocalLipschitzCompact PartialFunctionUP PartialFunctionBasic
  PartialFunctionSourceRestriction PartialMetricLipschitz RectifiableCoarea
  MeasureUP HausdorffMeasure CurrentRectifiableFieldUP CurrentRectifiableFieldLocus
  CurrentRectifiableImageCarrier.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_original_coarea]: the original
    intrinsic Jacobian, full fibres and weighted integral
    laws used in 4.1.30, p. 388,
    follow directly from the proved 3.2.22.
    G need only be locally Lipschitz on U;
    no global extension, derivative field, rank or
    fibre hypothesis is supplied by the caller. *)
Theorem current_rectifiable_original_coarea (R:realType)
    (h2:(1+1:R)!=0) n nu m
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
  @is_rectifiable_coarea R m n m nu
    (current_rectifiable_field_locus xi) (G @` current_rectifiable_field_locus xi)
    (partial_function_source_restrict (current_rectifiable_field_locus xi)
      (partial_function_total G)).
Proof.
move=>hXi hLocal.
pose X:=R_n R n.
pose Y:=R_n R nu.
pose NX:=inner_norm (@euclidean_inner_productP R n).
pose NY:=inner_norm (@euclidean_inner_productP R nu).
pose hNX:=inner_norm_real_norm (@euclidean_inner_productP R n).
pose hNY:=inner_norm_real_norm (@euclidean_inner_productP R nu).
pose W:=current_rectifiable_field_locus xi.
pose Z:=G @` W.
pose g:=partial_function_source_restrict W (partial_function_total G).
have[hZ hRectZ]:=@current_rectifiable_image_carrier R h2 n nu m U hU K xi G hXi hLocal.
have hCompactLip:=@norm_open_local_lipschitz_compact R X Y NX NY hNX hNY U G
  (smooth_compact_carrier K) hU hLocal (smooth_compact_is_compact K)
  (smooth_compact_in_domain K).
have[L [_ hBound]]:=hCompactLip.
have hDomain:partial_function_domain g=W.
  by rewrite /g partial_function_source_restrict_domain partial_function_total_domain setIT.
have hPartialLip:exists L,@is_partial_metric_lipschitz_bound R
    (inner_metric_space (@euclidean_inner_productP R n))
    (inner_metric_space (@euclidean_inner_productP R nu)) g L.
  exists L;split;first exact:hBound.1.
  move=>a b y z [hA hAY] [hB hBZ].
  change (G a=y) in hAY;change (G b=z) in hBZ.
  rewrite -hAY -hBZ.
  exact:(hBound.2 a b
    (@current_rectifiable_locus_in_compact R h2 n m U K xi hXi a hA)
    (@current_rectifiable_locus_in_compact R h2 n m U K xi hXi b hB)).
have hRange:partial_function_range g `<=` Z.
  by move=>y [x [hX hValue]];exists x.
exact:(@federer_3_2_22 R m n m nu W Z g (leqnn m)
  (current_rectifiable_field_rectifiable hXi)
  (@current_rectifiable_locus_measurable R h2 n m U K xi hXi)
  hRectZ hZ hDomain hPartialLip hRange).
Qed.
