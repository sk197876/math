(** Federer (1969), 4.1.30, pp. 387–388:
    the original partial map g=G restricted
    to W is approximately differentiable almost
    everywhere on W. Apply 3.2.19 after
    the existing compact plateau reduction, keeping
    the exact original partial source domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading SmoothCompactSet LipschitzUP LipschitzBasic
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction
  PartialSourceTotalAgreement MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureRestriction HausdorffMeasure MeasureApproximateDifferentialUP
  RectifiableDensityDifferentiability CurrentLipschitzGlobalPlateau
  CurrentRectifiableFieldUP CurrentRectifiableFieldLocus.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_approximate_differential_almost]:
    the actual approximate differential in the first
    image-current formula of 4.1.30, p. 388,
    exists almost everywhere on the original W.
    No global Lipschitz, differentiability-field or
    tangent-plane witness is a caller hypothesis. *)
Theorem current_rectifiable_approximate_differential_almost (R:realType)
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
  measure_almost_everywhere_on
    (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m)
    (current_rectifiable_field_locus xi) [set x|
      measure_approximately_differentiable_at
        (inner_norm (@euclidean_inner_productP R nu))
        (inner_norm_real_norm (@euclidean_inner_productP R n))
        (measure_restrict (@hausdorff_measure R
          (inner_metric_space (@euclidean_inner_productP R n)) m)
          (current_rectifiable_field_locus xi)) m
        (partial_function_source_restrict (current_rectifiable_field_locus xi)
          (partial_function_total G)) x].
Proof.
move=>hXi hLocal.
pose W:=current_rectifiable_field_locus xi.
pose H:=@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose hH:=@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
have[F [N [L [_ [hKN [_ [hAgree [hL [hBound _]]]]]]]]]:=
  @current_lipschitz_global_plateau_exists R n nu U hU K G hLocal.
have hFBound:@is_metric_lipschitz_bound R
    (inner_metric_space (@euclidean_inner_productP R n))
    (inner_metric_space (@euclidean_inner_productP R nu)) setT F L.
  split;first exact:ltW hL.
  move=>x y _ _;change (inner_norm (@euclidean_inner_productP R nu) (F x-F y)<=
    L*inner_norm (@euclidean_inner_productP R n) (x-y));exact:(@hBound x y).
have hOld:=@rectifiable_density_and_differentiability_global R m n nu W F
  (current_rectifiable_field_rectifiable hXi)
  (@current_rectifiable_locus_measurable R h2 n m U K xi hXi)
  (metric_lipschitz_of_bound hFBound).
have hPartial:=@partial_source_total_agreement (R_n R n) (R_n R nu) W F G
  (fun x hx=>@hAgree x (@hKN x (@current_rectifiable_locus_in_compact R h2 n m
    U K xi hXi x hx))).
apply:(measure_almost_everywhere_on_implication _ _ _).2.
apply:(measure_almost_everywhere_mono hH _
  ((measure_almost_everywhere_on_implication _ _ _).1 hOld))=>x hX hWX.
have hApprox:=(hX hWX).2.2.
by rewrite hPartial in hApprox.
Qed.
