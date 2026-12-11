(** Federer (1969), 4.1.30, p. 388:
    at a genuine critical intrinsic Jacobian,
    the original unnormalised exterior image is
    zero. The actual chart transfer reduces
    this to the preceding top-source singular
    image law. No value is assigned
    to the undefined normalized vector. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import AssociatedSubspace MeasureApproximateJacobianChart
  ModuleQuotient Hom RealNormUP NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct FiniteCoordinates ExteriorGrading ExteriorMaps
  FiniteExteriorPowers EuclideanLinearJacobian PartialFunctionUP
  PartialFunctionBasic PartialFunctionSourceRestriction
  PartialExteriorNormUP PartialExteriorMapUP PartialExteriorMapSealed
  PartialLinearChartGraph MeasureUP MeasureRestriction HausdorffMeasure
  MeasureApproximateTangentUP MeasureApproximateDifferentialUP
  MeasureApproximateDifferentialUniqueness RectifiableDifferentialChartUP
  RectifiableChartPullbackAlgebra RectifiableExteriorScaledTransfer
  CurrentTopImageMass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_critical_exterior_zero]: the
    critical-point cancellation needed in the original
    weighted-coarea argument of 4.1.30, p. 388.
    All differential data are actual original
    chart data; the result applies in
    every degree under its stated critical premise. *)
Theorem current_rectifiable_critical_exterior_zero
    (R:realType) (h2:(1+1:R)!=0) m n nu
    (W:set (R_n R n)) (C:set (R_n R m))
    (psi:R_n R m->R_n R n) (G:R_n R n->R_n R nu)
    (xi:R_n R n->exterior_power (R_n R n) m) w
    (d:partial_function (R_n R n) (R_n R nu))
    (hLinear:has_partial_linear_representative d)
    (z:exterior_power (R_n R nu) m):
  @is_rectifiable_differential_chart_point R m n nu W C psi G w->
  simple (xi w)->
  measure_approximate_tangent_cone
    (inner_norm_real_norm (@euclidean_inner_productP R n))
    (measure_restrict (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R n)) m) W) m w=
      [set v|FedererSimple.T (xi w) v]->
  is_measure_approximate_differential
    (inner_norm (@euclidean_inner_productP R nu))
    (inner_norm_real_norm (@euclidean_inner_productP R n))
    (measure_restrict (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R n)) m) W) m
    (partial_function_source_restrict W (partial_function_total G)) w d->
  is_partial_exterior_norm m d 0->
  partial_function_graph (@PartialExteriorMaps.value R (R_n R n) (R_n R nu)
    m d hLinear) (xi w) z->z=0.
Proof.
move=>[a [D [DF [d0 [_ [_ [hInjective [_ [_ [hCone [hApprox0 hChain]]]]]]]]]]]
  hSimple hAssociated hApprox hNorm hValue.
have hSame:d=d0:=measure_approximate_differential_unique hApprox hApprox0.
subst d0.
have hPlane:[set v|FedererSimple.T (xi w) v]=range D:=
  eq_trans (esym hAssociated) hCone.
pose omega:=e_lambda (@coordinate_basis R m) (ord_tuple m).
pose zeta:=@rectifiable_chart_scalar_coefficient R m n D (xi w)*:omega.
have[hInput _]:=@rectifiable_chart_pullback_algebra R m n D (xi w)
  hInjective (fun _=>conj hSimple hPlane).
have hDom:=measure_approximate_differential_specification_domain hApprox.
rewrite hCone in hDom.
have hGraph:=partial_linear_chart_graph hDom hChain.
have[z0 [hValue0 [hExterior [hJacobian _]]]]:=
  @rectifiable_exterior_scaled_chart_transfer R m n nu D DF d hLinear
    0 zeta (xi w) hInjective hGraph hNorm hInput.
have hSameValue:z=z0:=partial_function_single_valued hValue hValue0.
have hSingular:euclidean_linear_jacobian m DF=0 by rewrite hJacobian mul0r.
have hImageZero:=@current_top_image_singular_zero R h2 m nu DF zeta hSingular.
have hScale:euclidean_linear_jacobian m D*:z0=0.
  by rewrite -hExterior hImageZero.
have hPositive:0<euclidean_linear_jacobian m D:=
  (@euclidean_linear_jacobian_top_positive R m n D).2 hInjective.
have hCancel:=congr1 (fun v=>(euclidean_linear_jacobian m D)^-1*:v) hScale.
rewrite /= scalerA (mulVf (lt0r_neq0 hPositive)) scale1r scaler0 in hCancel.
by rewrite hSameValue.
Qed.
