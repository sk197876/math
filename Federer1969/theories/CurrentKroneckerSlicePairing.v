(** Federer (1969), 4.3.20, p. 463. Taking the smooth weight
    equal to one in the original ball pairing gives the
    total of the compact degree-zero slice. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext EuclideanBallVolume MetricClosedBalls
  AlternatingZero CurrentSpaces CurrentPointEvaluation CurrentSupportGeometry CurrentScalarCutoffs
  CurrentCompactSmoothValue CurrentCompactSmoothAgreement CurrentCompactZeroPushforwardTotal
  CurrentConstantFields CurrentZeroCovectorMaps CurrentEuclideanLinearSmooth CurrentProperSupport
  CurrentLipschitzCompactImage FlatCurrentsUP FlatCurrentFinite SmoothFormPullbackSealed
  CurrentIntersectionMaps CurrentKroneckerProductIndex CurrentKroneckerWeightedPairing
  MapSliceBallForm MapSliceCurrent MapSliceDefinition MapSliceSliceLaws
  MapSliceSmoothLimit MapSliceSupport MapSliceLimitExtension
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureIntegralUP
  MeasureCharacteristicIntegral MeasureIntegralUniqueness MeasureSubsetIntegral
  RealSubsetIntegralGraph SummableRealFunctionUP CharacteristicFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentKroneckerSlicePairing.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation d := (n+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation M i := (real_norm_metric_space (hN i)).
Local Notation U i := (@setT (X i)).
Local Notation hU i := (fun x : X i => fun _ : True => @norm_full_domain_interior R (X i) (N i) x).
Local Notation C i k := (@current_space R h2 i (U i) (hU i) k).
Local Notation DT i k := (@current_test_space R h2 i (U i) (hU i) k).
Local Notation cv i k := (@current_value R h2 i (U i) (hU i) k).
Local Notation tv i k := (@current_test_value R h2 i (U i) (hU i) k).
Local Notation spt i k := (@current_support R h2 i (U i) (hU i) k).
Local Notation Flat i k := (@is_flat_current R h2 i k (U i) (hU i)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation Ball r := (@metric_closed_ball R (M n) 0 r).
Local Notation ball_form r := (@map_slice_ball_form R h2 n 0 r).
Local Notation mass r := (@euclidean_unit_ball_volume R n * r^+n).
Local Notation f := (@current_intersection_difference R n).
Local Notation range := (fun (_ : X d) (_ : True) => (Logic.I : True)).
Local Notation hf := (@current_euclidean_linear_smooth R d n f (U d) (hU d)).
Local Notation hLip := (@map_slice_smooth_local_lipschitz R d n (U d) f hf).
Local Notation Proper P := (@is_current_proper_on_support R h2 d n n
  (U d) (hU d) (U n) P f range).
Local Notation local_index l P hp c := (@is_current_kronecker_product_index R h2 n l P hp c).
Local Notation contraction P hP r := (@map_slice_form_contraction R h2 d n 0%N
  (U d) (hU d) f hLip P hP (ball_form r)).
Local Notation pull := (@SmoothFormPullback.operator R h2 d n 0%N
  (U d) (U n) (hU d) (hU n) f range hf).
Local Notation At P hP Z := (@is_map_slice_at R h2 d n 0%N (U d) (hU d) f hLip P hP 0 Z).
Local Notation zf i := (@zero_form R (X i) R^o).

(** Source for [current_kronecker_constant_ball_pairing]: take the
    scalar weight equal to one, as in Federer 4.3.20, p. 463.
    The constant has integral equal to the original ball volume
    of 2.7.16, p. 135. *)
Lemma current_kronecker_constant_ball_pairing l (P : C d n) (hP : Flat d n P)
    (hp : Proper P) c (gamma : DT d 0%N) (W : set (M d)) :
  local_index l P hp c -> open W -> spt d n P `<=` W ->
  (forall z, W z -> tv d 0%N gamma z = zf d 1) ->
  exists delta : R, 0<delta /\ forall r : R, 0<r -> r<delta ->
    (-1:R)^+l * cv d 0%N (contraction P hP r) gamma = c * mass r.
Proof.
move=> hc hW hPW hOne.
pose one := @current_constant_form R h2 n (U n) (hU n) 0%N (zf n 1).
have hWeight x : @current_zero_form_coefficient R n (@current_smooth_value R h2 n (U n) (hU n) 0%N one x) = 1.
  rewrite (@current_constant_form_values R h2 n (U n) (hU n) 0%N (zf n 1) x Logic.I).
  exact: (@current_scalar_zero_form_inverse R n 1).
have [delta [hDelta hBall]] := @federer_4_3_20_kronecker_ball_pairing R h2 n l P hP hp c hc.
exists delta; split; first exact hDelta.
move=> r hr hSmall.
have [hC [a [hA hPair]]] := hBall one r hr hSmall.
rewrite (funext hWeight) in hA.
pose indicator x := if pselect (Ball r x) then (1:R) else 0.
have hIndicator : @is_characteristic_function R (X n) (Ball r) indicator.
  constructor=> x hx; by rewrite /indicator; case:pselect.
have hOpen := @euclidean_distribution_measure_open R n (~` Ball r)
  (closed_openC (@metric_closed_ball_closed R (M n) 0 r)).
have hBM := measure_measurable_complement hOpen.
rewrite setCK in hBM.
have hVol := @measure_characteristic_integral R (X n) Leb hLeb (Ball r) indicator hIndicator hBM.
rewrite (@map_slice_ball_volume R n 0 r (ltW hr)) in hVol.
have hVolA : is_measure_subset_integral Leb (Ball r)
    (real_total_integrand (fun _ => 1 : R)) (mass r)%:E.
  apply: (@real_subset_integral_total R (X n) Leb (Ball r) (fun _ => 1 : R) indicator (mass r)%:E _ _).2 hVol.
  - by move=> x hx; rewrite /indicator; case:pselect.
  by move=> x hx; rewrite /indicator; case:pselect.
have ea : a=mass r := EFin_inj (measure_integral_unique hA hVolA).
have hSupp := @federer_4_3_1_support R h2 d n 0%N (U d) (hU d) f hLip
  P hP (ball_form r) (@map_slice_ball_form_baire R h2 n 0 r).
have hCW : spt d 0%N (contraction P hP r) `<=` W := fun x hx => hPW x (hSupp x hx).2.
have hNear x : W x ->
    @current_smooth_value R h2 d (U d) (hU d) 0%N (pull one) x = tv d 0%N gamma x.
  move=> hx.
  by rewrite (@current_whole_smooth_scalar_pullback_value R h2 d n f hf one x) hWeight (hOne x hx).
rewrite (@current_compact_near_support_smooth_value R h2 d 0%N (U d) (hU d)
  (contraction P hP r) hC (pull one) gamma W hW hCW hNear) ea in hPair.
exact hPair.
Qed.

(** Source for [current_kronecker_zero_slice_total]: the last
    deduction from the displayed ball identity of Federer 4.3.20,
    p. 463. The compact scalar cutoff preserves the original
    zero-current total. *)
Theorem current_kronecker_zero_slice_total l (P : C d n) (hP : Flat d n P)
    (hp : Proper P) c (Z : C d 0%N) :
  local_index l P hp c -> At P hP Z ->
  exists hZ : @compact (M d) (spt d 0%N Z),
    (-1:R)^+l * @current_compact_total R h2 d (U d) (hU d) Z hZ = c.
Proof.
move=> hc hAt.
have [K hK] := hP.
have hPK := @flat_current_supported_support R h2 d n (U d) (hU d) K P hK.
have hZP : spt d 0%N Z `<=` spt d n P.
  move=> x hx.
  exact: (@federer_4_3_1_slice_support R h2 d n (U d) (hU d) f hLip 0%N
    P hP 0 Z hAt x hx).2.
have hZ := @current_support_compact_bound R h2 d 0%N (U d) (hU d) K Z (subset_trans hZP hPK).
have [gamma [W [hW [hKW [hWU hOne]]]]] := @current_compact_scalar_cutoff R h2 d (U d) (hU d) K.
have hPW := subset_trans hPK hKW.
have [delta [hDelta hVal]] := @current_kronecker_constant_ball_pairing l P hP hp c gamma W hc hW hPW hOne.
pose s := (-1:R)^+l.
pose G r := cv d 0%N (@map_slice_ball_quotient R h2 d n 0%N (U d) (hU d) f hLip P hP 0 r) gamma.
have hG : map_slice_radial_limit G (cv d 0%N Z gamma) := hAt gamma.
have hScaled : map_slice_radial_limit (fun r => s*G r) (s*cv d 0%N Z gamma).
  move=> e he; have [a [ha hA]] := hG e he.
  exists a; split=> // r hr hSmall.
  rewrite -mulrBr normrM /s normrX normrN normr1 expr1n mul1r.
  exact: hA r hr hSmall.
have hConstant : map_slice_radial_limit (fun r => s*G r) c.
  move=> e he; exists delta; split=> // r hr hSmall.
  have hMass : 0 < mass r := mulr_gt0 (@euclidean_unit_ball_volumeE R n).2 (exprn_gt0 n hr).
  have eG : s*G r = c.
    rewrite /G /map_slice_ball_quotient current_value_scale mulrCA hVal //.
    by rewrite [c * mass r]mulrC mulrA mulVf ?gt_eqF // mul1r.
  by rewrite eG subrr normr0.
exists hZ.
rewrite -(@current_compact_total_cutoff R h2 d (U d) (hU d) Z hZ gamma W hW
  (subset_trans hZP hPW) hWU hOne).
exact: (map_slice_radial_limit_unique hScaled hConstant).
Qed.
End CurrentKroneckerSlicePairing.
