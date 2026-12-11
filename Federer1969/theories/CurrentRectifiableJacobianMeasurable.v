(** Federer (1969), 3.2.22, pp. 259–260,
    used in 4.1.30, p. 388:
    the actual intrinsic Jacobian of the
    original local map is measurable on
    its unchanged partial domain. Apply the
    preceding theorem to an internal global
    plateau and keep the exact W-map. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import NormDifferentialUP
  RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading SmoothCompactSet LipschitzUP LipschitzBasic
  CurrentLipschitzGlobalPlateau PartialFunctionUP PartialFunctionBasic
  PartialFunctionSourceRestriction PartialZeroExtension PartialSourceTotalAgreement
  MeasureUP MeasureRestriction MeasurableFunctionUP RealMetricBackground
  RestrictedFunctionMeasurability HausdorffMeasure MeasureApproximateJacobian
  RectifiableCoareaJacobianMeasurable CurrentRectifiableFieldUP
  CurrentRectifiableFieldLocus CurrentRectifiableImageCarrier.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_original_jacobian_measurable]: the
    actual approximate Jacobian used in
    the first action and weighted-coarea proof
    of 4.1.30, p. 388. No
    measurable derivative, global Lipschitz bound or
    finite ambient Hausdorff measure is assumed. *)
Theorem current_rectifiable_original_jacobian_measurable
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
  @is_measure_measurable_function R
    [the choiceType of inner_metric_space (@euclidean_inner_productP R n)]
    [the topologicalType of real_line_metric R] (measure_restrict H W) jac /\
  @is_measure_measurable_function R
    [the choiceType of inner_metric_space (@euclidean_inner_productP R n)]
    [the topologicalType of real_line_metric R] H
    (partial_function_zero_extension (0:real_line_metric R) W jac).
Proof.
move=>hXi hLocal W H jac.
pose X:=inner_metric_space (@euclidean_inner_productP R n).
pose Y:=inner_metric_space (@euclidean_inner_productP R nu).
pose Z:=G @` W.
pose hH:=@hausdorff_measure_is_measure R X m.
have hW:=@current_rectifiable_locus_measurable R h2 n m U K xi hXi.
have[hZ hRectZ]:=@current_rectifiable_image_carrier R h2 n nu m U hU K xi G hXi hLocal.
have[F [N [Lip [_ [hKN [_ [hAgree [hPositive [hBound _]]]]]]]]]:=
  @current_lipschitz_global_plateau_exists R n nu U hU K G hLocal.
have hFBound:@is_metric_lipschitz_bound R X Y setT F Lip.
  split;first exact:ltW hPositive.
  move=>x y _ _;change (inner_norm (@euclidean_inner_productP R nu) (F x-F y)<=
    Lip*inner_norm (@euclidean_inner_productP R n) (x-y));exact:(@hBound x y).
have hF:=metric_lipschitz_of_bound hFBound.
have hWAgree:forall x,W x->F x=G x.
  move=>x hWX;apply:hAgree;apply:hKN.
  exact:(@current_rectifiable_locus_in_compact R h2 n m U K xi hXi x hWX).
have hRange:forall x,W x->Z (F x).
  move=>x hWX;exists x;first exact:hWX;exact:esym (@hWAgree x hWX).
have hMeas:=@rectifiable_coarea_jacobian_measurable R m n m nu W Z F
  (current_rectifiable_field_rectifiable hXi) hW hRectZ hZ hF hRange.
have hPartial:=@partial_source_total_agreement (R_n R n) (R_n R nu) W F G hWAgree.
rewrite hPartial in hMeas.
split;first exact:hMeas.
exact:(@restricted_measurable_zero_extension R X (real_line_metric R) H hH
  0 W jac hW hMeas).
Qed.
