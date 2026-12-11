(** Federer (1969), 4.1.31(1), p.389:
    the actual unsigned compact chart image
    agrees near the base point with
    the original orientation current, up to
    its one constant orientation sign. Use
    4.1.25's original full-fibre density action
    and retain every original target test. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import CurrentCoefficientNorms InnerConvex MetricSubsetBackground
  Hom Bilinear RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  NormOpenTopology NormCoordinateSystemUP NormLinearDomainLaws InnerNorm InnerMetric
  InnerNormTopologyAdapters HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingPairing CurrentSpaces CurrentSupportGeometry
  CurrentTestSupportValueZero CurrentOpenRestriction CurrentDensityAction CurrentRectifiableSourceUP
  SmoothCompactSet
  EuclideanSubmanifoldUP SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationExtension SubmanifoldOrientationAmbientAction
  SubmanifoldCompactChartUP SubmanifoldCompactChartCurrent SubmanifoldChartOrientationSign
  SubmanifoldCompactChartAreaDensity CharacteristicChartHausdorffAction
  CompactSummableMultivectors CompactSummableMultivectorAmbient
  EuclideanCharacteristicCurrent LipschitzUP LipschitzBasic CurrentFlatLipschitzPushforwardSealed
  CharacteristicFunctionUP CharacteristicFunctionSealed CurrentAreaNormalisedImageSealed
  CurrentAreaFibreDensitySealed CurrentAreaFibreOutsideSupport EuclideanDifferentialOrientationContinuity
  NormConvexConnected ConnectedSetType HausdorffMeasure MeasureUP MeasureAlmostUP
  MeasureAlmostBasic MeasureIntegralUP MeasureIntegralAlmostEquality MeasureIntegralUniqueness
  SummableRealFunctionUP SummableRealArithmetic PartialFunctionUP PartialFunctionExtensionUP
  MetricClosedBalls.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section CompactChartAgreement.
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
Local Notation BT := [the topologicalType of set_type (B : set XT)].
Variable zeta : BT->real_norm_metric_space (@current_vector_mass_real_norm R h2 n m).
Hypothesis hB : @is_euclidean_submanifold R n m 1%N B.
Hypothesis hZeta : @is_submanifold_orienting_field R h2 n m B zeta.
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
Variable Gamma : @current_space R h2 n U hU m.
Hypothesis hAction : @is_submanifold_orientation_current R h2 n m U hU B zeta Gamma.

(** Source for [submanifold_compact_chart_agreement]: one
    original sign gives equality of the
    actual current actions on every original
    compact test supported in the open chart.
    See Federer 4.1.31(1), p. 389. *)
Theorem submanifold_compact_chart_agreement :
  exists s : R,(s= 1 \/ s= -1) /\
    forall alpha : @current_test_space R h2 n U hU m,
      @current_test_support R h2 n m U hU alpha `<=` T ->
      @current_value R h2 n U hU m Gamma alpha=
        s*@current_value R h2 n U hU m P alpha.
Proof.
pose hCoordinate := compact_coordinate_original_chart hPatch.
have hVV0 : V `<=` V0.
  move=> u hu; exact: (compact_coordinate_source_subset hPatch
    (compact_coordinate_source_compact_inside hPatch (ltW hu))).
have hV : @open ST V.
  apply: (@inner_norm_openP R S (@euclidean_inner_product R m)
    (@euclidean_inner_productP R m) V).1; exact (@metric_open_ball_open R SI c r).
have hFormula : V=[set u | NS (u-c)<r].
  apply: funext=> u; apply: propext.
  by rewrite /V inner_metric_distanceE (real_seminorm_subtract hNS.1).
have hConvex : is_inner_convex V.
  rewrite hFormula; exact: (@norm_open_ball_convex R S NS hNS c r).
have hConnected := @norm_inner_convex_connected R S NS hNS V hConvex.
have [D [hD [hInjective [s [hSign hSignValues]]]]] :=
  @submanifold_chart_orientation_sign R h2 n m B T0 V0 V phi psi hCoordinate hVV0
    zeta hZeta hV hConnected.
have [g [hOn [hOff [hMeas hUnit]]]] :=
  @submanifold_orientation_measurable_extension R h2 n m B zeta hB hZeta.
have hGamma := @submanifold_orientation_current_ambient_action R h2 n m U hU B zeta
  g Gamma hB hOn hOff hAction.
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
exists s; split; first exact: hSign.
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
have hScaled := @real_total_integral_scale R X H
  (@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m)
  (fun y=>pairing (w y) (ev alpha y)) (action P alpha) s hIntegralP.
have hIntegralGamma : is_measure_integral H
    (real_total_integrand (fun y=>pairing (g y) (ev alpha y))) (s*action P alpha)%:E.
  apply: (measure_integral_almost_equal
    (@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m) hScaled).
  apply: (measure_almost_everywhere_mono
    (@hausdorff_measure_is_measure R (inner_metric_space (@euclidean_inner_productP R n)) m)
    _ hDomain)=> y [v hEta].
  have hValue : pairing (g y) (ev alpha y)=s*pairing (w y) (ev alpha y).
    case: (pselect (T y))=> [hyT|hyT].
    - case: (pselect (B y))=> [hyB|hyB].
      + have hImage : (psi @` V) y.
          by rewrite (compact_coordinate_patch_image hPatch); split.
        have [u hu huy] := hImage.
        have huA : A u := ltW hu.
        have hFuy : F u=y := eq_trans
          (compact_coordinate_inverse_extension_agreement hPatch huA) huy.
        have hAt : partial_function_graph Eta (F u) v by rewrite hFuy.
        have hDensity := @submanifold_compact_chart_area_value R h2 n m U B b
          T0 V0 phi psi T Z c r Phi F hPatch raw hRaw D hD hInjective u hu v hAt.
        pose q : Domain := exist _ u (mem_set hu).
        pose point := @submanifold_chart_manifold_point R n m B T0 V0 V phi psi
          hCoordinate hVV0 q.
        have hGValue : g y=s*:euclidean_differential_orientation (D u).
          rewrite -huy.
          have hPoint : g (psi u)=zeta point := hOn point.
          exact: (eq_trans hPoint (hSignValues q)).
        have hWValue : w y=euclidean_differential_orientation (D u) :=
          eq_trans (hW y v hEta) hDensity.
        by rewrite hGValue hWValue (bilZl (@pairing_bilinear R X R^o m)).
      + have hOutside : ~(F @` A) y.
          move=> hyImage; exact: hyB (@hImageB y hyImage).
        have hZero := @current_area_fibre_outside_support R h2 m n F raw A y v
          hRawOff hOutside ((@CurrentAreaFibreDensity.laws R h2 S n m F Summand y v).1 hEta).
        rewrite (hOff y hyB) (hW y v hEta) hZero
          (bil0l (@pairing_bilinear R X R^o m)) mulr0.
        reflexivity.
    - have hZero := @current_test_value_outside_support_bound R h2 n m U hU alpha T hAlpha y hyT.
      by rewrite /ev hZero !(bil0r (@pairing_bilinear R X R^o m)) mulr0.
  exists (s*pairing (w y) (ev alpha y))%:E; split.
  - apply/real_total_integrand_graph; reflexivity.
  - apply/real_total_integrand_graph; by rewrite hValue.
exact: (EFin_inj (measure_integral_unique (hGamma alpha) hIntegralGamma)).
Qed.
End CompactChartAgreement.
