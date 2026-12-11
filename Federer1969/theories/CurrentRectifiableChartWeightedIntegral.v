(** Federer (1969), 4.1.30, p. 388:
    the actual image of one original
    Omega chart current has the literal
    weighted Hausdorff integral over its compact
    chart image. Use 4.1.25 and the
    original univalent area transformation; every
    scalar auxiliary preserves its original partial graph. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import ExtendedRealOrderTopology
  ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading ExteriorMaps
  AlternatingForms AlternatingPairing PairingLinear CurrentSpaces SmoothCompactSet
  CompactSummableMultivectors CompactSummableMultivectorAmbient
  CompactSummableMultivectorDensity CurrentLipschitzLebesgueActionDensity
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzProofIndependence LipschitzUP LipschitzBasic MetricLipschitzComposition
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction
  PartialFunctionExtensionUP PartialFunctionExtensionality PartialZeroExtension
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralAlmostEquality
  MeasureSubsetIntegral MeasurableFunctionUP SummableRealFunctionUP
  HausdorffMeasure EuclideanLebesgueDimensions BorelRegularMeasureUP
  TopologicalBorel MeasureRestriction MeasureApproximateJacobian
  RectifiableCompactChartsUP RectifiableCompactChartLaws RectifiableChartDensityUP
  AreaExtendedTransformIntegrands AreaExtendedFiniteMultiplicity
  EuclideanCompactMultiplicity MappingChartMultiplicity
  CurrentLipschitzLebesgueActionIntegrand CurrentLipschitzLebesgueAction
  CurrentRectifiableFieldUP CurrentRectifiablePairingQuotientSealed
  CurrentRectifiableChartParameterProduct.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section RectifiableChartWeightedIntegral.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables m n nu:nat.
Local Notation X:=(R_n R m).
Local Notation Y:=(R_n R n).
Local Notation Z:=(R_n R nu).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R m)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation NZ:=(inner_norm (@euclidean_inner_productP R nu)).
Local Notation FullX:=(fun _:X=>True).
Local Notation FullZ:=(fun _:Z=>True).
Local Notation hFullX:=(fun (x:X) (_:True)=>norm_full_domain_interior NX x).
Local Notation hFullZ:=(fun (z:Z) (_:True)=>norm_full_domain_interior NZ z).
Variable lambda:R.
Variable U:set Y.
Hypothesis hU:forall y,U y->norm_domain_interior NY U y.
Variable K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U.
Variable xi:Y->exterior_power Y m.
Variable C:set X.
Variable psi:X->Y.
Variable F:Y->Z.
Variable b:R.
Variable zeta:@compact_summable_multivector_space R h2 m m FullX hFullX.
Hypothesis hLambda:1<lambda.
Hypothesis hXi:@is_current_rectifiable_field R h2 n m U K xi.
Hypothesis hChart:@is_uniform_compact_rectifiable_chart R m n lambda C psi.
Hypothesis hCW:psi @` C `<=` current_rectifiable_field_locus xi.
Hypothesis hF:@is_metric_lipschitz R
  (inner_metric_space (@euclidean_inner_productP R n))
  (inner_metric_space (@euclidean_inner_productP R nu)) setT F.
Hypothesis hZeta:@is_rectifiable_chart_density R h2 m n lambda
  (current_rectifiable_field_locus xi) C psi xi b zeta.
Local Notation W:=(current_rectifiable_field_locus xi).
Local Notation raw:=(@compact_summable_multivector_ambient_value R h2 m m FullX hFullX zeta).
Local Notation input:=(@compact_summable_multivector_current R h2 m m FullX hFullX zeta).
Local Notation hInput:=(@current_lipschitz_lebesgue_action_density_flat R h2 m m FullX hFullX zeta).
Local Notation hPsi:=(metric_lipschitz_of_bound (rectifiable_chart_global_bound hChart)).
Local Notation hComposite:=(metric_lipschitz_whole_composite hPsi hF).
Local Notation hCompositeLocal:=(metric_lipschitz_is_local hComposite).
Local Notation Q:=(@CurrentFlatLipschitzPushforward.value R h2 m nu m FullX FullZ
  hFullX hFullZ (fun a=>F (psi a)) (fun _ _=>Logic.I) hCompositeLocal input hInput).

(** Source for [current_rectifiable_chart_weighted_integral]: the
    original one-chart reduction of the current
    action in 4.1.30, p. 388.
    The scalar quotient and intrinsic Jacobian
    representatives preserve every actual partial value.
    No current-image formula is assumed as
    a premise of this supporting transfer. *)
Theorem current_rectifiable_chart_weighted_integral
    (phi:@current_test_space R h2 nu FullZ hFullZ m) (r J0:Y->R):
  is_partial_function_total_extension
    (@CurrentRectifiablePairingQuotient.value R n nu m W F xi
      (@current_test_value R h2 nu FullZ hFullZ m phi)) (fun y=>(r y)%:E)->
  is_partial_function_total_extension
    (measure_approximate_jacobian (measure_restrict (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R n)) m) W) m m
      (partial_function_source_restrict W (partial_function_total F))) J0->
  is_measure_subset_integral (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m) (psi @` C)
    (real_total_integrand (fun y=>r y*J0 y))
    (@current_value R h2 nu FullZ hFullZ m Q phi)%:E.
Proof.
move=>hR hJ0.
pose L:=@euclidean_lebesgue_measure R m.
pose hL:=euclidean_lebesgue_is_measure R m.
pose k:=@current_test_value R h2 nu FullZ hFullZ m phi.
pose action:=@current_lipschitz_lebesgue_action_integrand R m nu m
  (fun a=>F (psi a)) raw k.
pose value:=(@current_value R h2 nu FullZ hFullZ m Q phi)%:E.
have hOld:is_measure_integral L action value.
  pose hNormLocal:=@metric_lipschitz_is_local R
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R m)))
    (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R nu)))
    setT (fun a=>F (psi a)) hComposite.
  have hCurrent:=@current_flat_lipschitz_pushforward_data_independent
    R h2 m nu m FullX FullZ hFullX hFullZ (fun a=>F (psi a))
    (fun _ _=>Logic.I) (fun _ _=>Logic.I) hCompositeLocal hNormLocal input hInput hInput.
  rewrite /value hCurrent.
  exact:(@current_lipschitz_lebesgue_action R h2 m nu m zeta
    (fun a=>F (psi a)) hComposite phi).
have hCut:measure_almost_equal L action
    (partial_function_zero_extension (0%E : extended_real_line R) C action).
  apply:(measure_almost_everywhere_mono hL _
    (measurable_function_domain hOld.1))=>a [v hV].
  case:(pselect (C a))=>hCA.
  - exists v;split;first exact:hV.
    exact:(partial_function_zero_extension_on _ _ _ hCA).2 hV.
  - have[D [hD _]]:=(@current_lipschitz_lebesgue_action_integrand_graph
      R m nu m (fun a=>F (psi a)) raw k a v).1 hV.
    have hZero:partial_function_graph action a 0%E.
      apply:(@current_lipschitz_lebesgue_action_integrand_graph R m nu m
        (fun a=>F (psi a)) raw k a _).2.
      exists D;split;first exact:hD.
      by rewrite (rectifiable_chart_density_outside hZeta hCA) linear0
        -pairing_leftE linear0.
    exists 0%E;split;first exact:hZero.
    exact:(partial_function_zero_extension_off _ _ _ hCA).2 (erefl 0%E).
have hOldCut:=measure_integral_almost_equal hL hOld hCut.
have hAgreement:=@current_rectifiable_chart_parameter_product R h2 m n nu lambda
  U hU K xi C psi F k b zeta r J0 hLambda hXi hChart hCW hF hZeta hR hJ0.
have hSource:=measure_integral_almost_equal hL hOldCut (measure_almost_equal_sym hAgreement).
have hC:measure_measurable L C.
  apply:(borel_regular_borel_measurable hL (euclidean_lebesgue_borel_regular R m)).
  exact:closed_borel_set (compact_closed
    (@metric_hausdorff R (inner_metric_space (@euclidean_inner_productP R m)))
    (rectifiable_chart_compact hChart)).
have hFinite:=euclidean_compact_multiplicity_finite hPsi (rectifiable_chart_compact hChart).
have hTarget:=(@area_extended_finite_multiplicity_transform R m n psi C
  hPsi hC hFinite (fun y=>(r y*J0 y)%:E) value).1 hSource.
have hReal:real_total_integrand (fun y=>r y*J0 y)=
    partial_function_total (fun y=>(r y*J0 y)%:E:extended_real_line R).
  apply:partial_function_graph_extensionality=>y v.
  exact:real_total_integrand_graph.
rewrite hReal.
exact:(measure_integral_graph_equivalent
  (@univalent_multiplicity_weight_graph R (R_n R m) (R_n R n) C psi
    (fun y=>(r y*J0 y)%:E) (uniform_compact_chart_injective hChart)) hTarget).
Qed.
End RectifiableChartWeightedIntegral.
