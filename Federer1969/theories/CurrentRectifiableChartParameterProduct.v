(** Federer (1969), 4.1.30, p. 388:
    the original scalar auxiliary and Jacobian
    transfer identify the parameter integrand of
    each compact chart with the actual
    preceding Lebesgue-current action. The composite
    image Jacobian may vanish; its critical
    case is retained by 4.1.25. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import ExtendedRealOrderTopology SmoothCompactSet
  Hom RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading AlternatingForms CompactSummableMultivectors
  CompactSummableMultivectorAmbient LipschitzUP PartialFunctionUP PartialFunctionBasic
  PartialFunctionSourceRestriction PartialFunctionExtensionUP PartialZeroExtension
  PartialDensityProduct MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  HausdorffMeasure EuclideanLebesgueDimensions MeasureApproximateJacobian
  EuclideanLinearJacobian Jacobian EuclideanJacobianMeasurable
  RectifiableCompactChartsUP RectifiableParameterJacobianChain RectifiableChartDensityUP
  AreaExtendedTransformIntegrands CurrentAreaPairingQuotientTestSealed
  CurrentAreaPairingQuotientTestProduct CurrentLipschitzLebesgueActionIntegrand
  CurrentRectifiableFieldUP CurrentRectifiableFieldLocus
  CurrentRectifiablePairingQuotientSealed CurrentRectifiablePairingQuotientParameters.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_chart_parameter_product]:
    the three displayed chart transfers in
    the original proof of 4.1.30, p. 388,
    applied to the exact parameter integral.
    The auxiliary representatives preserve only original
    partial values; no derivative or normalized
    vector is assigned at an undefined point. *)
Theorem current_rectifiable_chart_parameter_product
    (R:realType) (h2:(1+1:R)!=0) m n nu (lambda:R)
    (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (C:set (R_n R m)) (psi:R_n R m->R_n R n)
    (F:R_n R n->R_n R nu)
    (k:R_n R nu->A_m (R_n R nu) R^o m) (b:R)
    (zeta:@compact_summable_multivector_space R h2 m m
      (fun _:R_n R m=>True)
      (fun (a:R_n R m) (_:True)=>norm_full_domain_interior
        (inner_norm (@euclidean_inner_productP R m)) a))
    (r J0:R_n R n->R):
  1<lambda->@is_current_rectifiable_field R h2 n m U K xi->
  @is_uniform_compact_rectifiable_chart R m n lambda C psi->
  psi @` C `<=` current_rectifiable_field_locus xi->
  @is_metric_lipschitz R
    (inner_metric_space (@euclidean_inner_productP R n))
    (inner_metric_space (@euclidean_inner_productP R nu)) setT F->
  @is_rectifiable_chart_density R h2 m n lambda
    (current_rectifiable_field_locus xi) C psi xi b zeta->
  is_partial_function_total_extension
    (@CurrentRectifiablePairingQuotient.value R n nu m
      (current_rectifiable_field_locus xi) F xi k) (fun y=>(r y)%:E)->
  is_partial_function_total_extension
    (measure_approximate_jacobian (measure_restrict (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R n)) m)
        (current_rectifiable_field_locus xi)) m m
      (partial_function_source_restrict (current_rectifiable_field_locus xi)
        (partial_function_total F))) J0->
  measure_almost_equal (@euclidean_lebesgue_measure R m)
    (area_extended_source_integrand psi C (fun y=>(r y*J0 y)%:E))
    (partial_function_zero_extension (0%E : extended_real_line R) C
      (@current_lipschitz_lebesgue_action_integrand R m nu m
        (fun a=>F (psi a))
        (@compact_summable_multivector_ambient_value R h2 m m
          (fun _:R_n R m=>True)
          (fun (a:R_n R m) (_:True)=>norm_full_domain_interior
            (inner_norm (@euclidean_inner_productP R m)) a) zeta) k)).
Proof.
move=>hLambda hXi hChart hCW hF hZeta hR hJ0.
pose W:=current_rectifiable_field_locus xi.
pose L:=@euclidean_lebesgue_measure R m.
pose hL:=euclidean_lebesgue_is_measure R m.
pose raw:=@compact_summable_multivector_ambient_value R h2 m m
  (fun _:R_n R m=>True)
  (fun (a:R_n R m) (_:True)=>norm_full_domain_interior
    (inner_norm (@euclidean_inner_productP R m)) a) zeta.
have hQuotient:=(measure_almost_everywhere_on_implication _ _ _).1
  (@current_rectifiable_pairing_quotient_parameters_almost R h2 m n nu lambda
    U hU K xi C psi F k b zeta hLambda hXi hChart hCW hF hZeta).
have hChain:=(measure_almost_everywhere_on_implication _ _ _).1
  (@rectifiable_parameter_jacobian_chain R m n nu lambda W C psi F J0
    hLambda hChart hCW (@current_rectifiable_locus_measurable R h2 n m U K xi hXi)
      (current_rectifiable_field_rectifiable hXi).2 hF hJ0).
apply:(measure_almost_everywhere_mono hL _
  (measure_almost_everywhere_and hL hQuotient hChain))=>a [hQ hAt].
case:(pselect (C a))=>hCA.
- have[t [hSourceQ hParameterQ]]:=hQ hCA.
  have hRValue:(r (psi a))%:E=t:=hR (psi a) t hSourceQ.
  rewrite -hRValue in hParameterQ.
  have[D [DF [hD [hDF hProduct]]]]:=hAt hCA.
  pose value:=((r (psi a)*J0 (psi a))*euclidean_linear_jacobian m D)%:E.
  exists value;split.
  + apply:(partial_function_zero_extension_on _ _ _ hCA).2.
    apply:(partial_density_product_graph _ _ _ _).2.
    exists (r (psi a)*J0 (psi a))%:E,(euclidean_linear_jacobian m D)%:E;split.
    * reflexivity.
    * split.
      -- exists (euclidean_linear_jacobian m D);split;last reflexivity.
         apply:(euclidean_jacobian_graph m setT psi a _).2;exists D;by split.
      -- by rewrite -EFinM.
  + apply:(partial_function_zero_extension_on _ _ _ hCA).2.
    apply:(@current_area_pairing_quotient_test_product_graph R h2 m nu
      (fun a=>F (psi a)) raw k a value).1.
    apply:(partial_density_product_graph _ _ _ _).2.
    exists (r (psi a))%:E,(euclidean_linear_jacobian m DF)%:E;split.
    * exact:hParameterQ.
    * split.
      -- exists (euclidean_linear_jacobian m DF);split;last reflexivity.
         apply:(euclidean_jacobian_graph m setT (fun a=>F (psi a)) a _).2.
         exists DF;by split.
      -- by rewrite -EFinM -hProduct mulrA.
- exists 0%E;split;
    exact:(partial_function_zero_extension_off _ _ _ hCA).2 (erefl 0%E).
Qed.
