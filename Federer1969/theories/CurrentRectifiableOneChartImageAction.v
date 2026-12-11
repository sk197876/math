(** Federer (1969), 4.1.30, p. 388:
    identify the actual Lipschitz image of
    one original chart-density current. The preceding
    real Omega chart density and its
    exact action determine the chart current;
    composition of the old actual images
    transfers 4.1.25 to the original chart piece. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import SummableRealFunctionUP
  ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading AlternatingForms
  CurrentSpaces SmoothCompactSet CompactSummableMultivectors CompactSummableMultivectorAmbient
  CompactSummableMultivectorDensity CurrentLipschitzLebesgueActionDensity
  CurrentDensityAction CharacteristicFunctionSealed LipschitzUP LipschitzBasic
  MetricLipschitzComposition MetricLocalLipschitzComposition
  FlatCurrentsUP CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic CurrentFlatLipschitzProofIndependence
  CurrentFlatLipschitzComposition PartialFunctionUP PartialFunctionBasic
  PartialFunctionSourceRestriction PartialFunctionExtensionUP MeasureUP MeasureRestriction
  MeasureIntegralUP MeasureSubsetIntegral HausdorffMeasure MeasureApproximateJacobian
  RectifiableCompactChartsUP RectifiableChartDensityUP RectifiableChartDensitySealed
  RectifiableChartImageAction CurrentRectifiableFieldUP CurrentRectifiableSourceUP
  CurrentRectifiablePairingQuotientSealed CurrentRectifiableChartWeightedIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section RectifiableOneChartImageAction.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables m n nu:nat.
Local Notation X:=(R_n R m).
Local Notation Y:=(R_n R n).
Local Notation Z:=(R_n R nu).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R m)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation NZ:=(inner_norm (@euclidean_inner_productP R nu)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNZ:=(inner_norm_real_norm (@euclidean_inner_productP R nu)).
Local Notation FullX:=(fun _:X=>True).
Local Notation FullY:=(fun _:Y=>True).
Local Notation FullZ:=(fun _:Z=>True).
Local Notation hX:=(fun (x:X) (_:True)=>norm_full_domain_interior NX x).
Local Notation hY:=(fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Local Notation hZ:=(fun (z:Z) (_:True)=>norm_full_domain_interior NZ z).
Variable lambda:R.
Variable K:smooth_compact_set hNY FullY.
Variable xi:Y->exterior_power Y m.
Variable C:set X.
Variable psi:X->Y.
Variable F:Y->Z.
Hypothesis hLambda:1<lambda.
Hypothesis hXi:@is_current_rectifiable_field R h2 n m FullY K xi.
Hypothesis hChart:@is_uniform_compact_rectifiable_chart R m n lambda C psi.
Hypothesis hCW:psi @` C `<=` current_rectifiable_field_locus xi.
Hypothesis hF:@is_metric_lipschitz R
  (inner_metric_space (@euclidean_inner_productP R n))
  (inner_metric_space (@euclidean_inner_productP R nu)) setT F.
Variable P:@current_space R h2 n FullY hY m.
Hypothesis hPFlat:@is_flat_current R h2 n m FullY hY P.
Hypothesis hPAction:@is_current_rectifiable_source R h2 n m FullY hY
  (fun y=>@CharacteristicFunction.value R Y (psi @` C) y*:xi y) P.
Local Notation hFLocal:=(metric_lipschitz_is_local hF).
Local Notation image:=(@CurrentFlatLipschitzPushforward.value R h2 n nu m
  FullY FullZ hY hZ F (fun _ _=>Logic.I) hFLocal P hPFlat).
Local Notation W:=(current_rectifiable_field_locus xi).

(** Source for [current_rectifiable_one_chart_image_action]: the
    original one-chart current identity in
    4.1.30, p. 388, after the
    printed injective parametrisation reduction. Flatness
    and the source-density action are the
    already derived properties of the chart
    current; no target action is assumed. *)
Theorem current_rectifiable_one_chart_image_action
    (phi:@current_test_space R h2 nu FullZ hZ m) (r J0:Y->R):
  is_partial_function_total_extension
    (@CurrentRectifiablePairingQuotient.value R n nu m W F xi
      (@current_test_value R h2 nu FullZ hZ m phi)) (fun y=>(r y)%:E)->
  is_partial_function_total_extension
    (measure_approximate_jacobian (measure_restrict (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R n)) m) W) m m
      (partial_function_source_restrict W (partial_function_total F))) J0->
  is_measure_subset_integral (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) m) (psi @` C)
    (real_total_integrand (fun y=>r y*J0 y))
    (@current_value R h2 nu FullZ hZ m image phi)%:E.
Proof.
move=>hR hJ0.
have[b hIntegral]:=current_rectifiable_field_summable hXi.
pose zeta:=@RectifiableChartDensity.value R h2 m n lambda FullY K xi C psi b
  hLambda hXi hChart hCW hIntegral.
have hZeta:=@RectifiableChartDensity.laws R h2 m n lambda FullY K xi C psi b
  hLambda hXi hChart hCW hIntegral.
pose input:=@compact_summable_multivector_current R h2 m m FullX hX zeta.
pose hInput:=@current_lipschitz_lebesgue_action_density_flat R h2 m m FullX hX zeta.
pose hPsi:=metric_lipschitz_of_bound (rectifiable_chart_global_bound hChart).
pose hPsiLocal:=@metric_lipschitz_is_local R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) setT psi hPsi.
pose Q:=@CurrentFlatLipschitzPushforward.value R h2 m n m FullX FullY hX hY
  psi (fun _ _=>Logic.I) hPsiLocal input hInput.
pose hQ:=(@CurrentFlatLipschitzPushforward.laws R h2 m n m FullX FullY hX hY
  psi (fun _ _=>Logic.I) hPsiLocal input hInput).1.
have hQAction:@is_current_rectifiable_source R h2 n m FullY hY
    (fun y=>@CharacteristicFunction.value R Y (psi @` C) y*:xi y) Q.
  exact:(@rectifiable_chart_image_action R h2 m n lambda W C psi xi b zeta hChart hZeta).
have hCurrent : Q = P :=@current_rectifiable_source_unique R h2 n m FullY hY _ Q P
  hQAction hPAction.
pose hComposite:=metric_lipschitz_whole_composite hPsi hF.
pose hCompositeLocal:=metric_lipschitz_is_local hComposite.
pose hCompositeImage:=fun (x:X) (_:True)=>Logic.I.
pose compositeImage:=@CurrentFlatLipschitzPushforward.value R h2 m nu m
  FullX FullZ hX hZ (fun x=>F (psi x)) hCompositeImage hCompositeLocal input hInput.
pose hComposedLocal:=@metric_local_lipschitz_composition R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY)
  (real_norm_metric_space hNZ) FullX FullY psi F (fun _ _=>Logic.I) hPsiLocal hFLocal.
have hData:=@current_flat_lipschitz_pushforward_data_independent
  R h2 m nu m FullX FullZ hX hZ (fun x=>F (psi x))
    hCompositeImage hCompositeImage hCompositeLocal hComposedLocal input hInput hInput.
have hComposition:=@current_flat_lipschitz_pushforward_composition
  R h2 m n nu m FullX FullY FullZ hX hY hZ psi F
    (fun _ _=>Logic.I) (fun _ _=>Logic.I) hPsiLocal hFLocal input hInput.
have hFinal:=@current_flat_lipschitz_pushforward_congruence
  R h2 n nu m FullY FullZ hY hZ F (fun _ _=>Logic.I) hFLocal
    Q P hQ hPFlat hCurrent.
have hImage:compositeImage=image:=eq_trans hData (eq_trans hComposition hFinal).
have hAction:=@current_rectifiable_chart_weighted_integral
  R h2 m n nu lambda FullY hY K xi C psi F b zeta
    hLambda hXi hChart hCW hF hZeta phi r J0 hR hJ0.
rewrite -hImage;exact:hAction.
Qed.
End RectifiableOneChartImageAction.
