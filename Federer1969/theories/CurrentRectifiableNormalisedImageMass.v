(** Federer (1969), 4.1.30, p. 388:
    each defined normalized fibre summand has the
    Euclidean norm of the original source vector.
    Use exactly the printed chart transfers and
    the preceding 4.1.25 mass law for top-degree
    source vectors. The intrinsic denominator is
    nonzero only on its original partial domain. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import AssociatedSubspace ModuleQuotient Hom RealNormUP NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanLinearMaps FiniteCoordinates ExteriorGrading ExteriorNorm FiniteExteriorPowers
  ExteriorMaps EuclideanLinearJacobian CurrentCoefficientNorms
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction
  PartialLinearChartGraph MeasureUP MeasureRestriction HausdorffMeasure
  MeasureApproximateTangentUP MeasureApproximateDifferentialUP
  MeasureApproximateDifferentialUniqueness MeasureApproximateJacobianChart
  RectifiableDifferentialChartUP RectifiableChartPullbackAlgebra
  RectifiableExteriorScaledTransfer CurrentSimpleVectorEuclideanNorm
  CurrentAreaNormalisedImageUP CurrentAreaNormalisedImageSealed CurrentAreaNormalisedImageMass
  CurrentRectifiableNormalisedImageUP CurrentRectifiableNormalisedImageSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_normalised_chart_mass]: the
    coefficient length in the final signed formula
    of 4.1.30, p. 388. Actual
    chart data and the original simple-tangent hypothesis
    reduce the coefficient to 4.1.25. The
    source-top and degree-zero norm laws retain arbitrary
    scalar values; no new simplicity convention is used. *)
Theorem current_rectifiable_normalised_chart_mass (R:realType)
    (h2:(1+1:R)!=0) m n nu (W:set (R_n R n)) (C:set (R_n R m))
    (psi:R_n R m->R_n R n) (G:R_n R n->R_n R nu)
    (xi:R_n R n->exterior_power (R_n R n) m) w
    (v:exterior_power (R_n R nu) m):
  W w->
  @is_rectifiable_differential_chart_point R m n nu W C psi G w->
  simple (xi w)->
  measure_approximate_tangent_cone
    (inner_norm_real_norm (@euclidean_inner_productP R n))
    (measure_restrict (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R n)) m) W) m w=
      [set z|FedererSimple.T (xi w) z]->
  partial_function_graph (@CurrentRectifiableNormalisedImage.value R n nu m W G xi) w v->
  @current_vector_mass R h2 nu m v=@current_vector_mass R h2 n m (xi w).
Proof.
move=>hIn [a [D [H [d [hA [hPoint [hInjective [hPsi [hComposite [hCone [hApprox hChain]]]]]]]]]]]
  hSimple hAssociated hUValue.
have hPlane:[set z|FedererSimple.T (xi w) z]=range D:=eq_trans (esym hAssociated) hCone.
pose omega:=e_lambda (@coordinate_basis R m) (ord_tuple m).
pose zeta:=@rectifiable_chart_scalar_coefficient R m n D (xi w)*:omega.
have[hInput hNorm]:=@rectifiable_chart_pullback_algebra R m n D (xi w)
  hInjective (fun _=>conj hSimple hPlane).
rewrite -(bool_irrelevance h2 (euclidean_two_nonzero R)) in hNorm.
have hDom:=measure_approximate_differential_specification_domain hApprox.
rewrite hCone in hDom.
have hGraph:=partial_linear_chart_graph hDom hChain.
have[hOutside|[d0 [hLinear [j [z0 [_ [hApprox0 [hJ [hNonzero [hZ0 hFormula]]]]]]]]]]:=
  (@CurrentRectifiableNormalisedImage.laws R n nu m W G xi w v).1 hUValue.
- exact:False_ind _ (hOutside.1 hIn).
- have hSame:d0=d:=measure_approximate_differential_unique hApprox0 hApprox.
  subst d0.
  have[z [hZ [_ [hProduct hNormalized]]]]:=@rectifiable_exterior_scaled_chart_transfer
    R m n nu D H d hLinear j zeta (xi w) hInjective hGraph hJ hInput.
  have hValues:z0=z:=partial_function_single_valued hZ0 hZ.
  rewrite hValues in hFormula.
  pose composite:=fun x=>G (psi x).
  pose vComposite:=(euclidean_linear_jacobian m H)^-1*:
    exterior_power_map (hom_as_linear H) m zeta.
  have hCompositeNonzero:euclidean_linear_jacobian m H!=0.
    have hChartNonzero := lt0r_neq0
      ((@euclidean_linear_jacobian_top_positive R m n D).2 hInjective).
    rewrite hProduct.
    exact: mulf_neq0 hNonzero hChartNonzero.
  have hCompositeValue:partial_function_graph
      (@CurrentAreaNormalisedImage.value R m nu composite (fun _=>zeta)) a vComposite.
    apply:(@CurrentAreaNormalisedImage.laws R m nu composite (fun _=>zeta) a vComposite).2.
    exists H;split;first exact:hComposite.
    split;first exact:hCompositeNonzero.
    reflexivity.
  have hMass:=@current_area_normalised_image_mass R h2 m nu composite (fun _=>zeta)
    a vComposite hCompositeValue.
  have hV:v=vComposite by rewrite hFormula /vComposite hNormalized.
  rewrite hV hMass (@current_top_vector_euclidean_norm R h2 m zeta) hNorm.
  exact:esym (@current_simple_vector_euclidean_norm R h2 n m (xi w) (fun _=>hSimple)).
Qed.
