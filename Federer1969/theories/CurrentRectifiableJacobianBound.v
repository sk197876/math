(** Federer (1969), 4.1.30, p. 388:
    a finite bound for the original
    intrinsic Jacobian follows from the preceding
    compact-chart coarea proof, 3.2.22, p. 260.
    The original map is replaced only
    inside the proof by a global
    plateau near its compact source. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import NormDifferentialUP
  RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading SmoothCompactSet LipschitzUP LipschitzBasic
  CurrentLipschitzGlobalPlateau PartialFunctionUP PartialFunctionBasic
  PartialFunctionSourceRestriction PartialFunctionExtensionUP PartialSourceTotalAgreement
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic HausdorffMeasure
  MeasureApproximateJacobian NonnegativePartialRealExtension TotalScalarCutoff
  RectifiableCoareaJacobianAlmostBound CurrentRectifiableFieldUP
  CurrentRectifiableFieldLocus.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_original_jacobian_bound]: the
    sufficient finite almost-everywhere bound used in
    the weighted-coarea proof of 4.1.30, p. 388.
    This reuses the actual earlier chart bound.
    No value at an undefined Jacobian point
    is imposed on the public partial graph. *)
Theorem current_rectifiable_original_jacobian_bound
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
  let H:=@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m in
  let jac:=measure_approximate_jacobian (measure_restrict H W) m m
    (partial_function_source_restrict W (partial_function_total G)) in
  exists C:R,0<C /\ measure_almost_everywhere H
    [set x|W x->forall j,partial_function_graph jac x j->j<=C].
Proof.
move=>hXi hLocal W H jac.
pose X:=inner_metric_space (@euclidean_inner_productP R n).
pose Y:=inner_metric_space (@euclidean_inner_productP R nu).
pose hH:=@hausdorff_measure_is_measure R X m.
have[J0 [hPositive hJ0]]:=@nonnegative_partial_real_extension R X jac
  (fun x j hJ=>measure_approximate_jacobian_nonnegative hJ).
have[F [N [Lip [_ [hKN [_ [hAgree [hLip [hBound _]]]]]]]]]:=
  @current_lipschitz_global_plateau_exists R n nu U hU K G hLocal.
have hFBound:@is_metric_lipschitz_bound R X Y setT F Lip.
  split;first exact:ltW hLip.
  move=>x y _ _;change (inner_norm (@euclidean_inner_productP R nu) (F x-F y)<=
    Lip*inner_norm (@euclidean_inner_productP R n) (x-y));exact:(@hBound x y).
have hF:=metric_lipschitz_of_bound hFBound.
have hWAgree:forall x,W x->F x=G x.
  move=>x hWX;apply:hAgree;apply:hKN.
  exact:(@current_rectifiable_locus_in_compact R h2 n m U K xi hXi x hWX).
have hPartial:=@partial_source_total_agreement (R_n R n) (R_n R nu) W F G hWAgree.
have hJ0F:is_partial_function_total_extension
    (measure_approximate_jacobian (measure_restrict H W) m m
      (partial_function_source_restrict W (partial_function_total F))) J0.
  rewrite hPartial;exact:hJ0.
have[C [hC hBoundC]]:=@rectifiable_coarea_jacobian_cutoff_bounded_almost
  R m n nu m W F J0 (current_rectifiable_field_rectifiable hXi)
    (@current_rectifiable_locus_measurable R h2 n m U K xi hXi) hF hJ0F.
exists C;split;first exact:hC.
apply:(measure_almost_everywhere_mono hH _ hBoundC)=>x hCX hWX j hJ.
change (is_true (total_scalar_cutoff W J0 x <= C)) in hCX.
rewrite (total_scalar_cutoff_on J0 hWX) (hJ0 x j hJ) in hCX.
exact:hCX.
Qed.
