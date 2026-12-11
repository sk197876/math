(** Federer (1969), 4.5.5, p. 478. Positive dilation of the actual
    characteristic top current is the characteristic current of the
    dilated measurable set. The exterior power and volume factors cancel. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness
  FiniteCoordinates ExteriorGrading FiniteExteriorPowers ExteriorMaps
  ExteriorMapScaling TensorUP AlternatingPairing Bilinear CurrentSpaces
  CurrentDomain
  CurrentEvaluation CurrentDensityUP CurrentDilation
  CurrentPushforwardIntegralAction
  CurrentImageDensityPairing CurrentIntegrationCriterion NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  EuclideanLebesgueDimensions EuclideanFullDomainMeasure
  EuclideanFullDomainSubsetIntegral
  EuclideanDilationPushforward EuclideanCharacteristicCurrent
  EuclideanCharacteristicRestriction
  EuclideanFundamentalCurrent EuclideanFundamentalCurrentVariation
  MeasureUP MeasureBasic MeasurePushforward PushforwardMeasurabilityTransfer
  PushforwardMeasurableSets MeasureScaleIntegral
  RestrictedIntegralIdentity ScaledSubsetIntegralTransport MeasureIntegralUP
  MeasureIntegralUniqueness MeasureIntegralAlmostEquality MeasureAlmostUP
  MeasureAlmostBasic
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  PartialFunctionExtensionality CovariantMeasureImage
  SummableRealFunctionUP SummableRealArithmetic
  GaussGreenCharacteristicRepresentation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenCharacteristicDilation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation F := (@setT X).
Local Notation hF := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation FT := (current_domain R n F).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Local Notation char A hA := (@euclidean_characteristic_current R h2 n A hA).
Local Notation ev := (@current_test_value R h2 n F hF n).
Local Notation value := (@current_value R h2 n F hF n).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation f := (@current_dilation_map R n r).
Local Notation g := (@current_dilation_map R n r^-1).
Local Notation c := (r ^+ n).

(** Source for [gauss_green_dilation_leb_pushforward]: the volume
    factor in the characteristic blow-up computation, Federer 4.5.5,
    p. 478, from 2.7.16. *)
Local Lemma gauss_green_dilation_leb_pushforward :
  measure_pushforward f Leb = measure_scale c^-1 Leb.
Proof.
have e : f = (fun x : X => (r^-1)^-1 *: x).
  by apply: funext=> x; rewrite current_dilation_mapE invrK.
by rewrite e euclidean_inverse_dilation_pushforward ?exprVn ?invr_gt0.
Qed.

(** Source for [gauss_green_characteristic_dilation_measurable]:
    the positive image set is Lebesgue measurable, as used in the
    characteristic blow-up of Federer 4.5.5, p. 478. *)
Lemma gauss_green_characteristic_dilation_measurable (A : set X) :
  measure_measurable Leb A -> measure_measurable Leb (f @` A).
Proof.
move=> hA.
have hgf : cancel f g by move=> x; exact: (@current_dilation_cancel R n r x hr).
have hfg : cancel g f.
  have hi : 0 < r^-1 by rewrite invr_gt0.
  move=> x; have h := @current_dilation_cancel R n r^-1 x hi.
  by rewrite invrK in h.
have eA : f @` A = g @^-1` A.
  apply/seteqP; split.
  - by move=> x [y hy <-]; change (A (g (f y))); rewrite hgf.
  by move=> x hx; exists (g x); [exact hx|exact: hfg x].
rewrite eA.
apply: (@measure_pushforward_preimage_measurable R X X g Leb A (can_inj hfg)).
have eG : g = (fun x : X => r^-1 *: x) by apply: funext=>
  x; rewrite current_dilation_mapE.
rewrite eG (@euclidean_inverse_dilation_pushforward R n r hr).
exact (@measure_scale_measurable R X Leb hm (r ^+ n) A hA).
Qed.

(** Source for [gauss_green_characteristic_dilation]: positive
    dilation of the original top characteristic current gives the
    current of the actual image set, Federer 4.5.5, p. 478. *)
Theorem gauss_green_characteristic_dilation (A : set X)
    (hA : measure_measurable Leb A) :
  @current_dilation R h2 n n r hr (char A hA) =
    char (f @` A) (gauss_green_characteristic_dilation_measurable hA).
Proof.
pose B := f @` A.
pose hB := gauss_green_characteristic_dilation_measurable hA.
pose T := char A hA.
pose hT := @euclidean_characteristic_current_representable R h2 n A hA.
pose mu := @NormalisedCurrent.measure R h2 n n F hF T hT.
pose xi := @NormalisedCurrent.auxiliary_density R h2 n n F hF T hT.
have [eMu hXi] := @gauss_green_characteristic_normalized_representation R h2 n A
  hA hT.
have hgf : cancel f g by move=> x; exact: (@current_dilation_cancel R n r x hr).
have hInj := can_inj hgf.
have ePre : f @^-1` B = A.
  apply/seteqP; split.
  - move=> x [y hy e]; by rewrite -(hInj _ _ e).
  by move=> x hx; exists x.
apply: (@current_values_extensional R h2 n n F hF)=> phi.
pose k x := pairing top (ev phi x).
pose v := value (char B hB) phi.
have hc : 0 < c := exprn_gt0 n hr.
have hi := @euclidean_characteristic_current_action R h2 n B hB phi.
have hSource := @scaled_subset_integral_transport R X X Leb Leb hm hm
  f c^-1 B (real_total_integrand k) v%:E hInj (ltac:(by rewrite invr_gt0))
  gauss_green_dilation_leb_pushforward hi.
have eComposition : partial_function_precompose f (real_total_integrand k) =
    real_total_integrand (fun x => k (f x)).
  apply: partial_function_graph_extensionality => x y.
  exact: (@precompose_total_integrand_graph R X X f k x y).
rewrite ePre eComposition -EFinM in hSource.
have hFT := (@euclidean_full_domain_subset_integral_iff R n A
  (fun x => k (f x)) (c^-1*v)%:E).1 hSource.
pose E := @euclidean_fundamental_current R h2 n.
pose hE := @euclidean_fundamental_current_representable R h2 n.
pose muE := @NormalisedCurrent.measure R h2 n n F hF E hE.
have hME := distribution_representation_measure
  (normalised_distribution_representation_laws (@NormalisedCurrent.laws R h2 n n
    F hF E hE)).
rewrite -(@euclidean_fundamental_current_variation R h2 n hE) in hFT.
have hFrom := (@restricted_integral_zero_extension_iff R FT muE hME _
  (real_total_integrand (fun x : FT => k (f (set_val x)))) (c^-1*v)%:E
  (@euclidean_restriction_set_measurable R h2 n A hA)).2 hFT.
rewrite -eMu in hFrom.
have hM := distribution_representation_measure
  (normalised_distribution_representation_laws (@NormalisedCurrent.laws R h2 n n
    F hF T hT)).
have hScale := real_total_integral_scale hM c hFrom.
rewrite mulrA mulfV ?gt_eqF // mul1r in hScale.
have hPush := @current_pushforward_original_integral_action R h2 n n n
  F F hF hF T hT f (@current_dilation_image R n r)
  (@current_dilation_smooth R n r) (@current_dilation_proper R h2 n n r hr T)
    phi.
have hPair : is_measure_integral mu
    (real_total_integrand (fun x : FT => c * k (f (set_val x))))
    (value (@current_dilation R h2 n n r hr T) phi)%:E.
  apply: (measure_integral_almost_equal hM hPush).
  apply: (measure_almost_everywhere_mono hM _ hXi)=> x hx.
  exists (c * k (f (set_val x)))%:E; split; last
    exact/real_total_integrand_graph.
  apply/real_total_integrand_graph.
  rewrite /current_image_density current_dilation_differential.
  have hScaleMap := @exterior_power_map_scale R X X (linear_id X)
    (hom_as_linear (@current_dilation_hom R n r)) r.
  rewrite hScaleMap; last by move=> y; rewrite hom_as_linearE
    -/(current_dilation_map r y) current_dilation_mapE.
  rewrite exterior_power_map_identity; change (xi x = top) in hx.
  change ((pairing (c *: xi x) (ev phi (f (set_val x))))%:E =
    (c * k (f (set_val x)))%:E).
  by rewrite hx (bilZl (@pairing_bilinear R X R^o n)).
exact: EFin_inj (measure_integral_unique hPair hScale).
Qed.
End GaussGreenCharacteristicDilation.
