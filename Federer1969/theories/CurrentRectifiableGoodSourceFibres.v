(** Federer (1969), 4.1.30, p. 388:
    the actual source orientation and preceding coarea
    tangent-image alternative hold at every original
    source point of almost every target fibre.
    Use 3.2.22 and transport the source-null
    remainder with the bound on the original compact carrier. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading AssociatedSubspace SmoothCompactSet
  LipschitzUP LipschitzBasic OpenLocalLipschitzCompact
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureRestriction HausdorffMeasure
  MeasureApproximateTangentUP RectifiableCoareaUP RectifiableCoareaImageUP
  CurrentRectifiableCoarea CurrentRectifiableFieldUP CurrentRectifiableFieldLocus
  HausdorffLipschitzSourceFibres.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_good_source_full_fibres]: the
    every-source-point qualification in the final fibre
    display of 4.1.30, p. 388,
    is obtained after removing the null image
    of the original bad source set. The
    target is the actual G(W); neither a
    Borel substitute nor a countable fibre is assumed. *)
Theorem current_rectifiable_good_source_full_fibres (R:realType)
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
  let W:=current_rectifiable_field_locus xi in
  let Z:=G @` W in
  measure_almost_everywhere
    (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R nu)) m)
    [set y|forall x,W x->G x=y->
      simple (xi x) /\
      measure_approximate_tangent_cone
        (inner_norm_real_norm (@euclidean_inner_productP R n))
        (measure_restrict (@hausdorff_measure R
          (inner_metric_space (@euclidean_inner_productP R n)) m) W) m x=
          [set v|FedererSimple.T (xi x) v] /\
      @is_rectifiable_coarea_image_point R m n m nu W Z G x].
Proof.
move=>hXi hLocal W Z.
pose X:=R_n R n.
pose Y:=R_n R nu.
pose NX:=inner_norm (@euclidean_inner_productP R n).
pose NY:=inner_norm (@euclidean_inner_productP R nu).
pose hNX:=inner_norm_real_norm (@euclidean_inner_productP R n).
pose hNY:=inner_norm_real_norm (@euclidean_inner_productP R nu).
pose H:=@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose hH:=@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
have hCoarea:=@current_rectifiable_original_coarea R h2 n nu m U hU K xi G hXi hLocal.
have hImage:=rectifiable_coarea_image_law hCoarea.
have hTangent:=current_rectifiable_field_tangent hXi.
have hGood:measure_almost_everywhere_on H W [set x|
    simple (xi x) /\
    measure_approximate_tangent_cone hNX (measure_restrict H W) m x=
      [set v|FedererSimple.T (xi x) v] /\
    @is_rectifiable_coarea_image_point R m n m nu W Z G x].
  apply:(measure_almost_everywhere_on_implication _ _ _).2.
  apply:(measure_almost_everywhere_mono hH _ (measure_almost_everywhere_and hH
    ((measure_almost_everywhere_on_implication _ _ _).1 hTangent)
    ((measure_almost_everywhere_on_implication _ _ _).1 hImage)))=>x [hT hI] hWX.
  split;first exact:(hT hWX).1.
  split;first exact:(hT hWX).2.
  have[z [d [j [[_ hPoint] [hApprox [hNorm hAlternative]]]]]]:=hI hWX.
  change (G x=z) in hPoint;rewrite -hPoint in hAlternative.
  exists d,j;by split;last split.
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
