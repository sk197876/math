(** Federer (1969), 4.3.20, p. 463. The signed contraction of
    the compact product by the pulled-back target ball
    pairs with \(\chi\circ f\) by the displayed integral. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions FiniteCoordinates AlternatingForms
  CurrentSpaces CurrentEvaluation CurrentCoefficientNorms CurrentZeroCovectorMaps
  CurrentSupportGeometry CurrentTestNearSupportAgreement CurrentCompactSmoothValue CurrentCompactSmoothAgreement
  CurrentContraction CurrentTestFormProduct CurrentEuclideanLinearSmooth
  CurrentProperSupport CurrentPushforwardSealed CurrentPushforwardProjection CurrentPushforwardCongruence
  CurrentFlatSmoothPushforward CurrentLipschitzCompactImage CurrentFlatLipschitzPushforwardSealed
  FlatCurrentsUP FlatCurrentUnion FlatCurrentFinite FlatCurrentSmoothContraction
  SmoothCutoffReplacement SmoothTestSpaces SmoothFormPullbackSealed
  CurrentIntersectionMaps CurrentKroneckerProductIndex CurrentKroneckerWeightedTopAction
  MapSliceBallForm MapSliceTopAction MapSliceCurrent MapSliceImage MapSliceSmoothLimit MapSliceSupport
  MetricClosedBalls MeasureSubsetIntegral SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentKroneckerWeightedPairing.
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
Local Notation E i := (@current_smooth_space R h2 i (U i) (hU i) 0%N).
Local Notation sv i := (@current_smooth_value R h2 i (U i) (hU i) 0%N).
Local Notation hE i := (@current_smooth_space_laws R h2 i (U i) (hU i) 0%N).
Local Notation inc i := (smooth_test_inclusion (hE i)).
Local Notation spt i k := (@current_support R h2 i (U i) (hU i) k).
Local Notation Flat i k := (@is_flat_current R h2 i k (U i) (hU i)).
Local Notation Ball r := (@metric_closed_ball R (M n) 0 r).
Local Notation ball_form r := (@map_slice_ball_form R h2 n 0 r).
Local Notation f := (@current_intersection_difference R n).
Local Notation range := (fun (_ : X d) (_ : True) => (Logic.I : True)).
Local Notation hf := (@current_euclidean_linear_smooth R d n f (U d) (hU d)).
Local Notation hLip := (@map_slice_smooth_local_lipschitz R d n (U d) f hf).
Local Notation Proper P := (@is_current_proper_on_support R h2 d n n
  (U d) (hU d) (U n) P f range).
Local Notation image P hp := (@CurrentPushforward.value R h2 d n n
  (U d) (U n) (hU d) (hU n) P f range hf hp).
Local Notation pull := (@SmoothFormPullback.operator R h2 d n 0%N
  (U d) (U n) (hU d) (hU n) f range hf).
Local Notation Cut i chi := (@current_contraction R h2 i 0%N n (U i) (hU i) chi).
Local Notation local_index l P hp c := (@is_current_kronecker_product_index R h2 n l P hp c).
Local Notation contraction P hP r := (@map_slice_form_contraction R h2 d n 0%N
  (U d) (hU d) f hLip P hP (ball_form r)).
Local Notation slice_image P hP psi := (@map_slice_image R h2 d n 0%N (U d) (hU d) f hLip P hP psi).
Local Notation as_scalar chi :=
  (fun x => @current_zero_form_coefficient R n (sv n chi x)).

(** Source for [federer_4_3_20_kronecker_ball_pairing]:
    the displayed identity in Federer 4.3.20, p. 463,
    for every smooth scalar \(\chi\) and sufficiently small
    radius. The scalar pullback is tested by a compact
    replacement near the original support, using 4.1.1,
    p. 345. Move the weight to the image by the projection
    formula of 4.1.7, p. 359. *)
Theorem federer_4_3_20_kronecker_ball_pairing l (P : C d n) (hP : Flat d n P)
    (hp : Proper P) c :
  local_index l P hp c ->
  exists delta : R, 0<delta /\ forall (chi : E n) (r : R), 0<r -> r<delta ->
    exists (hC : @compact (M d) (spt d 0%N (contraction P hP r))) (I : R),
      is_measure_subset_integral (@euclidean_lebesgue_measure R n) (Ball r)
        (real_total_integrand (as_scalar chi)) I%:E /\
      (-1:R)^+l * @current_compact_smooth_value R h2 d 0%N (U d) (hU d)
        (contraction P hP r) hC (pull chi) = c*I.
Proof.
move=> hc.
pose Q := image P hp.
pose s := (-1:R)^+l.
have hQ := @current_kronecker_subtraction_flat R h2 n P hp hP.
have h0 : Flat n n 0 := @flat_current_zero R h2 n n (U n) (hU n).
have hSQ : Flat n n (s*:Q).
  have h := @flat_current_linear_combination R h2 n n (U n) (hU n) s Q 0 hQ h0.
  by rewrite addr0 in h.
have [delta [hDelta hBall]] := @current_kronecker_top_weighted_ball_action R h2 n (s*:Q) c hSQ hc.
exists delta; split; first exact hDelta.
move=> chi r hr hSmall.
have [K hK] := hP.
have hPK := @flat_current_supported_support R h2 d n (U d) (hU d) K P hK.
pose A := A_m (X d) R^o 0%N.
pose AN := @current_form_comass R h2 d 0%N.
pose hAN := @current_form_comass_real_norm R h2 d 0%N.
pose Replace := @smooth_cutoff_replacement R (X d) A (N d) AN (hN d) hAN d
  (@coordinate_basis R d) (@coordinate_basisP R d) (U d) (hU d) (E d) (sv d) (hE d) K.
pose gamma := Replace (pull chi).
have [W [hW [hKW [_ hAgree]]]] :=
  @smooth_cutoff_replacement_agrees_near_compact R (X d) A (N d) AN (hN d) hAN d
    (@coordinate_basis R d) (@coordinate_basisP R d) (U d) (hU d) (E d) (sv d) (hE d) K.
have hPW := subset_trans hPK hKW.
have eCut : Cut d (inc d gamma) P = Cut d (pull chi) P.
  apply: (@current_values_extensional R h2 d n (U d) (hU d))=> psi.
  rewrite !current_contraction_evaluation.
  apply: (@current_test_near_support_values_equal R h2 d n (U d) (hU d) P _ _ W hW hPW).
  move=> x hx.
  by rewrite (@current_test_form_product_values R h2 d 0%N n (U d) (hU d) (inc d gamma) psi x Logic.I)
    (@current_test_form_product_values R h2 d 0%N n (U d) (hU d) (pull chi) psi x Logic.I)
    (hAgree (pull chi) x hx).
pose hpCut := @current_pushforward_smooth_contraction_proper R h2 d n 0%N n
  (U d) (U n) (hU d) (hU n) P f range hf hp chi.
have hpGamma : Proper (Cut d (inc d gamma) P) by rewrite eCut.
have eImage : slice_image P hP gamma = Cut n chi Q.
  rewrite /map_slice_image.
  rewrite (@current_flat_lipschitz_pushforward_smooth R h2 d n n
    (U d) (U n) (hU d) (hU n) f range hLip (Cut d (inc d gamma) P)
    (@map_slice_contraction_flat R h2 d n 0%N (U d) (hU d) P gamma hP) hf hpGamma).
  rewrite (@current_pushforward_current_congruence R h2 d n n (U d) (U n) (hU d) (hU n)
    f range hf (Cut d (inc d gamma) P) (Cut d (pull chi) P) hpGamma hpCut eCut).
  exact: (@current_pushforward_smooth_projection R h2 d n 0%N n
    (U d) (U n) (hU d) (hU n) P f range hf hp chi).
have hCut : Flat n n (Cut n chi Q).
  have [L hL] := hQ; exists L.
  exact: (@flat_current_smooth_contraction_supported R h2 n 0%N n (U n) (hU n) L chi Q hL).
have hForm := @map_slice_ball_form_baire R h2 n 0 r.
have hSupp := @federer_4_3_1_support R h2 d n 0%N (U d) (hU d) f hLip P hP (ball_form r) hForm.
have hCP : spt d 0%N (contraction P hP r) `<=` spt d n P := fun x hx => (hSupp x hx).2.
have hC := @current_support_compact_bound R h2 d 0%N (U d) (hU d) K
  (contraction P hP r) (subset_trans hCP hPK).
have [I [hI hValue]] := hBall chi r hr hSmall.
exists hC, I; split; first exact hI.
rewrite (@current_compact_near_support_smooth_value R h2 d 0%N (U d) (hU d)
  (contraction P hP r) hC (pull chi) gamma W hW (subset_trans hCP hPW)
  (fun x hx=>esym (hAgree (pull chi) x hx))).
rewrite (@map_slice_form_contraction_value R h2 d n 0%N (U d) (hU d) f hLip P hP
  (ball_form r) hForm gamma) /map_slice_functional muln0 expr0 mul1r eImage.
have hZ := @map_slice_top_action_linear R h2 n 1 0 0 (ball_form r) hForm h0 h0.
rewrite scale1r add0r mul1r in hZ.
have hZero : @map_slice_top_action R h2 n 0 (ball_form r) = 0.
  have eq := congr1 (fun a => a-@map_slice_top_action R h2 n 0 (ball_form r)) hZ.
  by rewrite subrr addrK in eq; symmetry.
have hLinear := @map_slice_top_action_linear R h2 n s (Cut n chi Q) 0 (ball_form r) hForm hCut h0.
rewrite addr0 -(linZ (hom_linear (Cut n chi))) hValue hZero addr0 in hLinear.
exact: esym hLinear.
Qed.
End CurrentKroneckerWeightedPairing.
