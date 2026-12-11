(** Federer (1969), 4.1.30, pp. 387–388:
    the unnormalised exterior coefficient of the
    action integral has a conull source domain.
    The simple-tangent assumption puts xi in the
    exact exterior domain. Critical points are
    retained, without a nonzero-Jacobian condition. *)
From mathcomp Require Import boolp all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading AssociatedSubspace SmoothCompactSet LipschitzUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureRestriction HausdorffMeasure
  MeasureApproximateTangentUP MeasureApproximateDifferentialUP MeasureApproximateDifferentialSealed
  PartialExteriorMapUP PartialExteriorMapSealed PartialExteriorSimpleTangent
  ApproximateDifferentialExteriorModel CurrentRectifiableFieldUP
  CurrentRectifiableApproximateDifferentialDomain CurrentRectifiableDifferentialImageUP
  CurrentRectifiableDifferentialImageSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_differential_image_conull_domain]:
    the source integrand in 4.1.30,
    p. 388, is genuinely defined almost
    everywhere from the original field and local
    map. No off-domain derivative or exceptional
    coefficient is assigned a default value. *)
Theorem current_rectifiable_differential_image_conull_domain (R:realType)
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
  measure_almost_everywhere
    (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m)
    (partial_function_domain (@CurrentRectifiableDifferentialImage.value R n nu m
      (current_rectifiable_field_locus xi) G xi)).
Proof.
move=>hXi hLocal.
pose X:=R_n R n.
pose Y:=R_n R nu.
pose NX:=inner_norm (@euclidean_inner_productP R n).
pose NY:=inner_norm (@euclidean_inner_productP R nu).
pose hNX:=inner_norm_real_norm (@euclidean_inner_productP R n).
pose hNY:=inner_norm_real_norm (@euclidean_inner_productP R nu).
pose W:=current_rectifiable_field_locus xi.
pose H:=@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose hH:=@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
pose mu:=measure_restrict H W.
pose hMu:=measure_restrict_is_measure hH W.
pose g:=partial_function_source_restrict W (partial_function_total G).
have hApprox:=@current_rectifiable_approximate_differential_almost R h2 n nu m
  U hU K xi G hXi hLocal.
have hApproxImp:measure_almost_everywhere H [set x|W x->
    measure_approximately_differentiable_at NY hNX mu m g x].
  exact:(measure_almost_everywhere_on_implication _ _ _).1 hApprox.
have hTangentImp:measure_almost_everywhere H [set x|W x->
    simple (xi x) /\ measure_approximate_tangent_cone hNX mu m x=
      [set v|FedererSimple.T (xi x) v]].
  exact:(measure_almost_everywhere_on_implication _ _ _).1
    (current_rectifiable_field_tangent hXi).
apply:(measure_almost_everywhere_mono hH _
  (measure_almost_everywhere_and hH hApproxImp hTangentImp))=>x [hApproxX hTangentX].
case:(pselect (W x))=>hWX.
- have hAt:=hApproxX hWX.
  pose d:=@MeasureApproximateDifferential.value R X Y NX NY hNX hNY mu m hMu g x hAt.
  have hD:=@MeasureApproximateDifferential.laws R X Y NX NY hNX hNY mu m hMu g x hAt.
  have hLinear:=@measure_approximate_differential_partial_linear_model R X Y NX NY
    hNX hNY mu m g x d hMu hD.
  have hContain:forall v,FedererSimple.T (xi x) v->
      measure_approximate_tangent_cone hNX mu m x v.
    move=>v hv;by rewrite (hTangentX hWX).2.
  have[z hZ]:=@partial_exterior_simple_tangent_value_exists R h2 X Y m NX NY hNX
    mu g x d hLinear (xi x) hD (hTangentX hWX).1 hContain.
  exists z.
  apply:(@CurrentRectifiableDifferentialImage.laws R n nu m W G xi x z).2.
  right;exists d,hLinear;split;first exact:hWX.
  by split.
- exists 0;apply:(@CurrentRectifiableDifferentialImage.laws R n nu m W G xi x 0).2.
  left;by split.
Qed.
