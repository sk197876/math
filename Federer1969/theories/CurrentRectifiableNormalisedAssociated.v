(** Federer (1969), 4.1.30, p. 388:
    a nonzero original normalized summand is
    associated with the range of its
    actual partial approximate differential. The printed
    chart transfer reduces this to 4.1.25;
    no ambient differential is chosen publicly. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import PartialMetricLipschitz ModuleQuotient Hom RealNormUP NormDifferentialUP
  NormDifferentialDirectional InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates ExteriorGrading
  ExteriorMaps FiniteExteriorPowers AssociatedSubspace EuclideanLinearJacobian
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction
  PartialLinearChartGraph MeasureUP MeasureRestriction HausdorffMeasure
  MeasureApproximateTangentUP MeasureApproximateDifferentialUP
  MeasureApproximateDifferentialUniqueness MeasureApproximateJacobianChart
  RectifiableDifferentialChartUP RectifiableChartPullbackAlgebra
  RectifiableExteriorScaledTransfer CurrentAreaNormalisedImageUP
  CurrentAreaNormalisedImageSealed CurrentAreaNormalisedImageAssociated
  CurrentRectifiableNormalisedImageUP CurrentRectifiableNormalisedImageSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_normalised_chart_associated]:
    the associated-plane claim used for every
    original source point in the last
    display of 4.1.30, p. 388.
    The conclusion retains the original partial
    approximate differential, including degree zero. *)
Theorem current_rectifiable_normalised_chart_associated
    (R:realType) (h2:(1+1:R)!=0) m n nu
    (W:set (R_n R n)) (C:set (R_n R m))
    (psi:R_n R m->R_n R n) (G:R_n R n->R_n R nu)
    (xi:R_n R n->exterior_power (R_n R n) m) w v:
  W w->
  @is_rectifiable_differential_chart_point R m n nu W C psi G w->
  simple (xi w)->
  measure_approximate_tangent_cone
    (inner_norm_real_norm (@euclidean_inner_productP R n))
    (measure_restrict (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R n)) m) W) m w=
      [set z|FedererSimple.T (xi w) z]->
  partial_function_graph (@CurrentRectifiableNormalisedImage.value R n nu m W G xi) w v->
  v!=0->
  exists d:partial_function (R_n R n) (R_n R nu),
    is_measure_approximate_differential
      (inner_norm (@euclidean_inner_productP R nu))
      (inner_norm_real_norm (@euclidean_inner_productP R n))
      (measure_restrict (@hausdorff_measure R
        (inner_metric_space (@euclidean_inner_productP R n)) m) W) m
      (partial_function_source_restrict W (partial_function_total G)) w d /\
    [set z|FedererSimple.T v z]=partial_function_range d.
Proof.
move=>hW [a [D [DF [d [_ [_ [hInjective [_ [hComposite [hCone [hApprox hChain]]]]]]]]]]]
  hSimple hAssociated hValue hV.
have hPlane:[set z|FedererSimple.T (xi w) z]=range D:=
  eq_trans (esym hAssociated) hCone.
pose omega:=e_lambda (@coordinate_basis R m) (ord_tuple m).
pose zeta:=@rectifiable_chart_scalar_coefficient R m n D (xi w)*:omega.
have[hInput _]:=@rectifiable_chart_pullback_algebra R m n D (xi w)
  hInjective (fun _=>conj hSimple hPlane).
have hDom:=measure_approximate_differential_specification_domain hApprox.
rewrite hCone in hDom.
have hGraph:=partial_linear_chart_graph hDom hChain.
have[hOutside|[d0 [hLinear [j [z0 [_ [hApprox0 [hJ [hNonzero [hZ0 hFormula]]]]]]]]]]:=
  (@CurrentRectifiableNormalisedImage.laws R n nu m W G xi w v).1 hValue.
- exfalso;exact:hOutside.1 hW.
- have hSame:d0=d:=measure_approximate_differential_unique hApprox0 hApprox.
  subst d0.
  have[z [hZ [_ [hProduct hNormalized]]]]:=@rectifiable_exterior_scaled_chart_transfer
    R m n nu D DF d hLinear j zeta (xi w) hInjective hGraph hJ hInput.
  have hValues:z0=z:=partial_function_single_valued hZ0 hZ.
  rewrite hValues in hFormula.
  have hCompositeNonzero:euclidean_linear_jacobian m DF!=0.
    have hChartNonzero := lt0r_neq0
      ((@euclidean_linear_jacobian_top_positive R m n D).2 hInjective).
    rewrite hProduct.
    exact: mulf_neq0 hNonzero hChartNonzero.
  have hCompositeValue:partial_function_graph
      (@CurrentAreaNormalisedImage.value R m nu (fun x=>G (psi x)) (fun _=>zeta)) a v.
    apply:(@CurrentAreaNormalisedImage.laws R m nu (fun x=>G (psi x))
      (fun _=>zeta) a v).2.
    exists DF;split;first exact:hComposite.
    split;first exact:hCompositeNonzero.
    by rewrite /current_area_normalised_image_coefficient hNormalized -hFormula.
  have[E [hE [_ hAssociatedImage]]]:=@current_area_normalised_image_associated
    R m nu (fun x=>G (psi x)) (fun _=>zeta) a v hCompositeValue hV.
  have hEEquals:E=DF:=@norm_differential_unique R (R_n R m) (R_n R nu)
    (inner_norm (@euclidean_inner_productP R m))
    (inner_norm (@euclidean_inner_productP R nu))
    (inner_norm_real_norm (@euclidean_inner_productP R m))
    (inner_norm_real_norm (@euclidean_inner_productP R nu)) setT
    (fun x=>G (psi x)) a E DF hE hComposite.
  rewrite hEEquals in hAssociatedImage.
  have hRange:partial_function_range d=range DF.
    apply/seteqP;split=>y.
    + move=>[x hXY].
      have[b [_ hBY]]:=(hGraph x y).1 hXY.
      by exists b.
    + move=>[b _ hBY];exists (D b).
      apply:(hGraph (D b) y).2;exists b;by split.
  exists d;split;first exact:hApprox.
  by rewrite hRange.
Qed.
