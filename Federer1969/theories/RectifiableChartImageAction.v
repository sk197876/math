(** This real-coefficient analytic prerequisite is used for
    Federer 4.1.28(4) to (3), pp. 385–386,
    and again for the injective-chart reduction in
    4.1.30, p. 388. It uses no equivalence
    from 4.1.28, no integer multiplicity and no
    normality hypothesis. *)
(** Federer (1969), 4.1.30, p. 388:
    identify the actual Lipschitz image of one
    real Omega chart density with the original
    Hausdorff density on its compact chart image.
    Use 4.1.25 and the complete fibre sum;
    undefined summands keep their original domains. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading ExteriorMaps EuclideanLinearJacobian AlternatingPairing CurrentSpaces CurrentDensityAction
  CurrentCoefficientNorms CompactSummableMultivectors CompactSummableMultivectorDensity
  CompactSummableMultivectorAmbient CurrentLipschitzLebesgueActionDensity
  CurrentFlatLipschitzPushforwardSealed LipschitzUP LipschitzBasic
  RectifiableCompactChartsUP RectifiableCompactChartLaws RectifiableChartDensityUP
  EuclideanLebesgueDimensions EuclideanRectifiableNullImage HausdorffMeasure
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality
  MeasureIntegralUP MeasureIntegralAlmostEquality SummableRealFunctionUP MeasurableFunctionUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionExtensionUP PartialFunctionExtensionSealed
  CharacteristicFunctionUP CharacteristicFunctionSealed
  CurrentAreaNormalisedImageUP CurrentAreaNormalisedImageSealed
  CurrentAreaFibreSumUP CurrentAreaFibreDensitySealed
  CurrentAreaFibreDensityMeasurable CurrentAreaFibreOutsideSupport
  CurrentAreaFibreSingleSupport CurrentLipschitzHausdorffAction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section ChartImageAction.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables m n:nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation FullX := (fun _ : X=>True).
Local Notation FullY := (fun _ : Y=>True).
Local Notation hFullX := (fun (x:X) (_:True)=>norm_full_domain_interior NX x).
Local Notation hFullY := (fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Variable lambda:R.
Variable W:set Y.
Variable C:set X.
Variable f:X->Y.
Variable xi:Y->exterior_power Y m.
Variable b:R.
Variable zeta:@compact_summable_multivector_space R h2 m m FullX hFullX.
Hypothesis hChart:is_uniform_compact_rectifiable_chart lambda C f.
Hypothesis hZeta:@is_rectifiable_chart_density R h2 m n lambda W C f xi b zeta.
Local Notation raw := (@compact_summable_multivector_ambient_value R h2 m m FullX hFullX zeta).
Local Notation T := (@compact_summable_multivector_current R h2 m m FullX hFullX zeta).
Local Notation hFlat := (@current_lipschitz_lebesgue_action_density_flat R h2 m m FullX hFullX zeta).
Local Notation hLip := (metric_lipschitz_of_bound (rectifiable_chart_global_bound hChart)).
Local Notation hLocal := (@metric_lipschitz_is_local R (real_norm_metric_space hNX)
  (real_norm_metric_space hNY) setT f hLip).
Local Notation hImage := (fun (x:X) (_:True)=>Logic.I).
Local Notation Q := (@CurrentFlatLipschitzPushforward.value R h2 m n m
  FullX FullY hFullX hFullY f hImage hLocal T hFlat).
Local Notation H := (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m).
Local Notation hH := (@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m).
Local Notation u := (@CurrentAreaNormalisedImage.value R m n f raw).
Local Notation eta := (@CurrentAreaFibreDensity.value R h2 X n m f u).
Local Notation good := (@rectifiable_chart_density_good R h2 m n W f xi zeta).
Local Notation cut := (fun y=>@CharacteristicFunction.value R Y (f @` C) y*:xi y).

(** Source for [rectifiable_chart_image_fibre_value]: at each
    good chart parameter, the exact original full
    fibre sum in 4.1.30, p. 388,
    equals xi at the target point. Terms
    outside C are proved zero, and no
    source point is removed from the fibre. *)
Theorem rectifiable_chart_image_fibre_value a y v:
  C a->good a->f a=y->partial_function_graph eta y v->v=xi y.
Proof.
move=>hA [D [hD [hInjective [_ [hTransfer _]]]]] hPoint hEta.
have hPositive:=(@euclidean_linear_jacobian_top_positive R m n D).2 hInjective.
have hNonzero:euclidean_linear_jacobian m D!=0:=lt0r_neq0 hPositive.
have hInput:partial_function_graph u a (xi y).
  apply:(@CurrentAreaNormalisedImage.laws R m n f raw a (xi y)).2.
  exists D;split;first exact:hD.
  split;first exact:hNonzero.
  rewrite /current_area_normalised_image_coefficient hTransfer hPoint scalerA.
  by rewrite mulVf // scale1r.
have hSum:=(@CurrentAreaFibreDensity.laws R h2 X n m f u y v).1 hEta.
apply:(@current_area_fibre_sum_single_support R h2 X n m f u y v a (xi y)
  hSum hPoint hInput)=>x w hXY hXA hValue.
have hNotC:~C x.
  move=>hX.
  have hSame:x=a:=uniform_compact_chart_injective hChart hX hA (eq_trans hXY (esym hPoint)).
  by move:hXA;rewrite hSame eqxx.
have[E [_ [_ hFormula]]]:=(@CurrentAreaNormalisedImage.laws R m n f raw x w).1 hValue.
by rewrite -hFormula /current_area_normalised_image_coefficient
  (rectifiable_chart_density_outside hZeta hNotC) linear0 scaler0.
Qed.

(** Source for [rectifiable_chart_image_density_almost_equal]: the
    injective-chart density reduction in 4.1.30,
    p. 388, is an actual almost equality
    of the original fibre density and xi
    on the original compact image, extended by
    zero. The exceptional image is Hausdorff-null
    by 2.10.11; no default differential is used. *)
Theorem rectifiable_chart_image_density_almost_equal
    (w:Y->exterior_power Y m):
  is_partial_function_total_extension eta w->
  measure_almost_everywhere H [set y|w y=cut y].
Proof.
move=>hW.
pose Bad:=C `\` good.
have hBadImage:H (f @` Bad)=0.
  exact:euclidean_lipschitz_null_image hLip (rectifiable_chart_density_transfer hZeta).
have hOutside:measure_almost_everywhere H (~` (f @` Bad)).
  by rewrite /measure_almost_everywhere setCK.
have hDomain:=measurable_function_domain
  (@current_area_fibre_density_measurable R h2 m n zeta f hLip).
have hBoth:=measure_almost_everywhere_and hH hOutside hDomain.
apply:(measure_almost_everywhere_mono hH _ hBoth)=>y [hNotBad [v hValue]].
change (w y = cut y).
have hAt:w y=v:=hW y v hValue.
case:(pselect ((f @` C) y))=>hInImage.
- have[a hA hPoint]:=hInImage.
  have hGood:good a.
    apply:contrapT=>hNot;apply:hNotBad;exists a;last exact:hPoint.
    by split.
  have hFibre:=rectifiable_chart_image_fibre_value hA hGood hPoint hValue.
  by rewrite /cut (characteristic_on_set (@CharacteristicFunction.laws R Y (f @` C)) hInImage)
    scale1r hAt hFibre.
- have hFibre:=@current_area_fibre_outside_support R h2 m n f raw C y v
    (rectifiable_chart_density_outside hZeta) hInImage
    ((@CurrentAreaFibreDensity.laws R h2 X n m f u y v).1 hValue).
  by rewrite /cut (characteristic_off_set (@CharacteristicFunction.laws R Y (f @` C)) hInImage)
    scale0r hAt hFibre.
Qed.

(** Source for [rectifiable_chart_image_action]: the actual
    one-chart equality H^m wedge xi=f_#(L^m wedge zeta)
    in the proof of 4.1.30, p. 388.
    It holds for every original compact target
    test and arbitrary signed real source coefficients. *)
Theorem rectifiable_chart_image_action:
  @is_current_density_action R h2 n m H cut Q.
Proof.
pose w:=@PartialFunctionExtension.value Y (exterior_power Y m) eta 0%R.
have hW:=@PartialFunctionExtension.laws Y (exterior_power Y m) eta 0%R.
have hAction:=@current_lipschitz_hausdorff_action R h2 m n zeta f hLip w hW.
have hEqual:=rectifiable_chart_image_density_almost_equal hW.
move=>phi.
apply:(measure_integral_almost_equal hH (hAction phi)).
apply:(measure_almost_everywhere_mono hH _ hEqual)=>y hY.
change (w y = cut y) in hY.
exists (pairing (w y) (@current_test_value R h2 n FullY hFullY m phi y))%:E.
split;apply/real_total_integrand_graph;first reflexivity.
by rewrite -hY.
Qed.
End ChartImageAction.
