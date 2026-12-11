(** Federer (1969), 4.1.31(2), pp.389–390:
    the normalized coordinate differential orients
    a local open manifold section. Its
    actual Hausdorff current agrees there with
    the unsigned compact chart image. No
    orientation of the entire B is assumed. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  NormOpenTopology NormCoordinateSystemUP NormLinearDomainLaws InnerNorm InnerMetric
  InnerNormTopologyAdapters HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingPairing CurrentSpaces CurrentSupportGeometry
  CurrentTestSupportValueZero CurrentOpenRestriction CurrentDensityAction CurrentRectifiableSourceUP
  SmoothCompactSet
  EuclideanSubmanifoldUP SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationExtension SubmanifoldOrientationAmbientAction
  SubmanifoldCompactChartUP SubmanifoldCompactChartCurrent SubmanifoldChartOrientationSign
  SubmanifoldCompactChartAreaDensity CharacteristicChartHausdorffAction
  SubmanifoldCoordinateOrientation SubmanifoldOpenRestriction
  CompactSummableMultivectors CompactSummableMultivectorAmbient
  EuclideanCharacteristicCurrent LipschitzUP LipschitzBasic CurrentFlatLipschitzPushforwardSealed
  CharacteristicFunctionUP CharacteristicFunctionSealed CurrentAreaNormalisedImageSealed
  CurrentAreaFibreDensitySealed CurrentAreaFibreOutsideSupport EuclideanDifferentialOrientationContinuity
  NormConvexConnected ConnectedSetType HausdorffMeasure MeasureUP MeasureAlmostUP
  MeasureAlmostBasic MeasureIntegralUP MeasureIntegralAlmostEquality MeasureIntegralUniqueness
  SummableRealFunctionUP SummableRealArithmetic PartialFunctionUP PartialFunctionExtensionUP
  MetricClosedBalls
  NormClassOneUP MetricSubsetBackground.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section CoordinateChartAgreement.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation S := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NS := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNS := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation ST := (real_norm_metric_space hNS).
Local Notation SI := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation FullS := (fun _ : S=>True).
Local Notation FullX := (fun _ : X=>True).
Local Notation hFullS := (fun (u : S) (_ : True)=>norm_full_domain_interior NS u).
Local Notation hFullX := (fun (x : X) (_ : True)=>norm_full_domain_interior NX x).
Local Notation H := (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m).
Variables U B : set X.
Hypothesis hU : forall x,U x->norm_domain_interior NX U x.
Hypothesis hB : @is_euclidean_submanifold R n m 1%N B.
Variable b : X.
Variables T0 : set X.
Variables V0 : set S.
Variables (phi : X->S) (psi : S->X).
Variables (T : set X) (Z : set S) (c : S) (r : R).
Variables (Phi : X->S) (F : S->X).
Hypothesis hPatch : @is_submanifold_compact_coordinate_patch R n m U B b
  T0 V0 phi psi T Z c r Phi F.
Local Notation K := (@submanifold_compact_coordinate_source R m c r).
Local Notation A := (smooth_compact_carrier K).
Local Notation V := ([set u : SI | @mdist R SI c u<r]).
Local Notation Domain := (metric_subset (V : set ST)).
Local Notation hA := (@submanifold_compact_coordinate_source_measurable R m c r).
Local Notation hBound := (@submanifold_compact_coordinate_source_bounded R m c r).
Local Notation Source := (@euclidean_characteristic_current R h2 m A hA).
Local Notation hFlat := (@submanifold_compact_coordinate_source_flat R h2 m c r).
Let hLip : @is_metric_lipschitz R ST XT FullS F :=
  compact_coordinate_inverse_extension_lipschitz hPatch.
Let hLocal := @metric_lipschitz_is_local R ST XT FullS F hLip.
Local Notation Q := (@CurrentFlatLipschitzPushforward.value R h2 m n m
  FullS FullX hFullS hFullX F (fun _ _=>Logic.I) hLocal Source hFlat).
Local Notation P := (@submanifold_compact_chart_current R h2 n j U B hU b
  T0 V0 phi psi T Z c r Phi F hPatch).
Variable W : set X.
Hypothesis hWOpen : @open XT W.
Hypothesis hWT : W `<=` T.
Local Notation QPatch := (B `&` W).
Variable D : S->Hom S X.
Hypothesis hD : is_norm_class_one_field NS NX V0 psi D.
Hypothesis hInjective : forall u,V0 u->injective (D u).
Local Notation eta := (@submanifold_coordinate_orientation R h2 n m QPatch phi D).
Hypothesis hOrientation : @is_submanifold_orienting_field R h2 n m QPatch eta.
Variable Gamma : @current_space R h2 n U hU m.
Hypothesis hAction : @is_submanifold_orientation_current R h2 n m U hU QPatch eta Gamma.

(** Source for [submanifold_coordinate_chart_test_agreement]:
    on every original test in W,
    the local oriented integral equals the
    actual compact characteristic chart image.
    All field values are taken on
    their original valid full-fibre domains.
    See Federer 4.1.31(2), pp. 389–390. *)
Theorem submanifold_coordinate_chart_test_agreement :
  forall alpha : @current_test_space R h2 n U hU m,
    @current_test_support R h2 n m U hU alpha `<=` W ->
    @current_value R h2 n U hU m Gamma alpha=
      @current_value R h2 n U hU m P alpha.
Proof.
pose hCoordinate := compact_coordinate_original_chart hPatch.
have hQPatch := @euclidean_submanifold_open_restriction R n m 1%N B W hB hWOpen.
have [g [hOn [hOff [hMeas hUnit]]]] :=
  @submanifold_orientation_measurable_extension R h2 n m QPatch eta hQPatch hOrientation.
have hGamma := @submanifold_orientation_current_ambient_action R h2 n m U hU QPatch eta
  g Gamma hQPatch hOn hOff hAction.
have [xi [hRaw [w [hW [hDomain hQ]]]]] :=
  @characteristic_chart_hausdorff_action R h2 m n A hA hBound F hLip.
pose raw := @compact_summable_multivector_ambient_value R h2 m m FullS hFullS xi.
pose Summand := @CurrentAreaNormalisedImage.value R m n F raw.
pose Eta := @CurrentAreaFibreDensity.value R h2 S n m F Summand.
have hRawOff u : ~A u -> raw u=0.
  move=> hu; by rewrite /raw hRaw
    (characteristic_off_set (@CharacteristicFunction.laws R S A) hu) scale0r.
have hImageB : F @` A `<=` B.
  move=> x [u hu <-].
  rewrite (compact_coordinate_inverse_extension_agreement hPatch hu).
  exact: (norm_coordinate_backward_membership hCoordinate
    (compact_coordinate_source_subset hPatch
      (compact_coordinate_source_compact_inside hPatch hu))).1.
move=> alpha hAlpha.
pose ev := @current_test_value R h2 n U hU m.
pose action := @current_value R h2 n U hU m.
have hIntegralP : is_measure_integral H
    (real_total_integrand (fun y=>pairing (w y) (ev alpha y))) (action P alpha)%:E.
  have hOriginal := hQ (@current_open_test_extension R h2 n m U FullX hU hFullX
    (fun _ _=>Logic.I) alpha).
  have hFunction : (fun y=>pairing (w y)
      (@current_test_value R h2 n FullX hFullX m
        (@current_open_test_extension R h2 n m U FullX hU hFullX
          (fun _ _=>Logic.I) alpha) y))=
      (fun y=>pairing (w y) (ev alpha y)).
    apply: funext=> y; by rewrite current_open_test_extension_values.
  rewrite hFunction in hOriginal.
  rewrite /submanifold_compact_chart_current current_open_restriction_evaluation.
  exact: hOriginal.
have hIntegralGamma : is_measure_integral H
    (real_total_integrand (fun y=>pairing (g y) (ev alpha y))) (action P alpha)%:E.
  apply: (measure_integral_almost_equal
    (@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m) hIntegralP).
  apply: (measure_almost_everywhere_mono
    (@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m)
    _ hDomain)=> y [v hEta].
  have hValue : pairing (g y) (ev alpha y)=pairing (w y) (ev alpha y).
    case: (pselect (W y))=> [hyW|hyW].
    - case: (pselect (B y))=> [hyB|hyB].
      + have hImage : (psi @` V) y.
          by rewrite (compact_coordinate_patch_image hPatch); split; [exact: hyB|exact: @hWT y hyW].
        have [u hu huy] := hImage.
        have huA : A u := ltW hu.
        have hFuy : F u=y := eq_trans
          (compact_coordinate_inverse_extension_agreement hPatch huA) huy.
        have hAt : partial_function_graph Eta (F u) v by rewrite hFuy.
        have hDensity := @submanifold_compact_chart_area_value R h2 n m U B b
          T0 V0 phi psi T Z c r Phi F hPatch raw hRaw D hD hInjective u hu v hAt.
        pose q : set_type (QPatch : set XT) := exist _ y (mem_set (conj hyB hyW)).
        have huV0 := compact_coordinate_source_subset hPatch
          (compact_coordinate_source_compact_inside hPatch huA).
        have hGValue : g y=euclidean_differential_orientation (D u).
          have hOnQ := hOn q.
          change (g y=euclidean_differential_orientation (D (phi y))) in hOnQ.
          have hParameter : phi y=u.
            by rewrite -huy (norm_coordinate_cancel hCoordinate huV0).
          by rewrite hParameter in hOnQ.
        have hWValue : w y=euclidean_differential_orientation (D u) :=
          eq_trans (hW y v hEta) hDensity.
        by rewrite hGValue hWValue.
      + have hOutside : ~(F @` A) y.
          move=> hyImage; exact: hyB (@hImageB y hyImage).
        have hZero := @current_area_fibre_outside_support R h2 m n F raw A y v
          hRawOff hOutside ((@CurrentAreaFibreDensity.laws R h2 S n m F Summand y v).1 hEta).
        have hOutsideQ : ~QPatch y by move=> h; exact: hyB h.1.
        rewrite (hOff y hOutsideQ) (hW y v hEta) hZero
          !(bil0l (@pairing_bilinear R X R^o m)).
        reflexivity.
    - have hZero := @current_test_value_outside_support_bound R h2 n m U hU alpha W hAlpha y hyW.
      by rewrite /ev hZero !(bil0r (@pairing_bilinear R X R^o m)).
  exists (pairing (w y) (ev alpha y))%:E; split.
  - apply/real_total_integrand_graph; reflexivity.
  - apply/real_total_integrand_graph; by rewrite hValue.
exact: (EFin_inj (measure_integral_unique (hGamma alpha) hIntegralGamma)).
Qed.
End CoordinateChartAgreement.
