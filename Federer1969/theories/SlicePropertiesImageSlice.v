(** Federer (1969), 4.3.2 (7), second conclusion, pp. 438 and 440:
    "G#<T,H o G,y> = <G#T,H,y> for L^n almost all y."

    Proof, p. 440: "The second conclusions holds because (5) implies
    that L^n almost all points y in R^n satisfy the condition
    F_K[T restricted (H o G)^# phi_rho - <T,H o G,y>] -> 0 as rho -> 0+
    with phi_rho = B(y,rho) ^ Omega/[alpha(n) rho^n], hence
    F_(G(K))[(G#T) restricted H^# phi_rho - G#<T,H o G,y>] -> 0 as
    rho -> 0+."  The first conclusion of (7) (federer_4_3_2_7_contraction)
    gives G#[T restricted (H o G)^# phi_rho] = (G#T) restricted H^#
    phi_rho; the F_(G(K)) estimate is 4.1.14 for Lipschitz maps
    (current_flat_lipschitz_pushforward_flat_bound); F_(G(K))
    convergence implies convergence on every test form, so G#<T,H o G,y>
    is the limit defining <G#T,H,y> (4.3.1).

    Recorded proof detail: (5) requires K to be a Lipschitz
    neighbourhood retract in U; Federer applies it to T in F_(m,K)(U)
    for an arbitrary compact K.  By the separation property of 4.1.29,
    p. 387 (compact_lipschitz_retract_enlargement), K lies in a compact
    Lipschitz neighbourhood retract L c U, and F_(m,K)(U) c F_(m,L)(U)
    (4.1.12); slice_image_slice_retract treats the retract case.
    Divergence: as in federer_4_3_2_7_contraction, the flatness of G#T
    is a hypothesis (hGT); the flatness of <T,H o G,y> is part of the
    conclusion. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations
  EuclideanInnerProduct AlternatingForms CurrentFlatFormSeminormLaws
  CurrentDomain CurrentSpaces CurrentFlatNorm CurrentFlatDualSeminormBasic
  CurrentPointEvaluation FlatCurrentsUP FlatCurrentUnion FlatCurrentSpaces
  LinearSubspaceRepresentationUP SmoothCompactSet SmoothTestSpaces
  LipschitzUP LipschitzConstantSealed OpenLocalLipschitzCompact
  MetricLocalLipschitzComposition LipschitzNeighbourhoodRetractUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic EuclideanLebesgueDimensions
  EuclideanBallVolume CurrentLipschitzCompactImage
  CurrentLipschitzFlatCoefficient CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic
  CurrentCompactLipschitzPushforwardFlatBound MapSliceBallForm
  MapSliceDefinition MapSliceCurrent MapSliceContinuity
  MapSliceLimitExtension SlicePropertiesFlat
  SlicePropertiesImageApproximation SlicePropertiesImageContraction
  SlicePropertiesFlatEndpoint CurrentFlatCompactMonotone
  CompactLipschitzRetractEnlargement.
From mathcomp Require Import lra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceImageSlice.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N P n k:nat.
Local Notation X:=(R_n R N).
Local Notation Z:=(R_n R P).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NZ:=(inner_norm (@euclidean_inner_productP R P)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNZ:=(inner_norm_real_norm (@euclidean_inner_productP R P)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation ZT:=(real_norm_metric_space hNZ).
Local Notation YT:=(real_norm_metric_space hNY).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable V:set Z.
Hypothesis hV:forall z,V z->norm_domain_interior NZ V z.
Arguments hU : clear implicits.
Arguments hV : clear implicits.
Variable G:X->Z.
Hypothesis hGImage:forall x,U x->V (G x).
Arguments hGImage : clear implicits.
Hypothesis hGLocal:@is_locally_metric_lipschitz R XT ZT U G.
Variable H:Z->Y.
Hypothesis hH:@is_locally_metric_lipschitz R ZT YT V H.
Local Notation f:=(fun x:X=>H (G x)).
Local Notation fl:=(@metric_local_lipschitz_composition R XT ZT YT U V G H
  hGImage hGLocal hH).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation CV d:=(@current_space R h2 P V hV d).
Local Notation DV d:=(@current_test_space R h2 P V hV d).
Local Notation valueV d:=(@current_value R h2 P V hV d).
Local Notation flat d:=(@is_flat_current R h2 N d U hU).
Local Notation flatV d:=(@is_flat_current R h2 P d V hV).
Local Notation FlatK d K:=(@is_flat_current_supported_in R h2 N d U hU K).
Local Notation PushG d T hT:=(@CurrentFlatLipschitzPushforward.value
  R h2 N P d U V hU hV G hGImage hGLocal T hT).
Local Notation SF T hT phi:=(@map_slice_form_contraction R h2 N n k U hU f
  fl T hT phi).
Local Notation sliceF T hT y:=(@map_slice R h2 N n k U hU f fl T hT y).
Local Notation sliceH Q hQ y:=(@map_slice R h2 P n k V hV H hH Q hQ y).
Local Notation quotH Q hQ y r:=(@map_slice_ball_quotient R h2 P n k V hV H
  hH Q hQ y r).
Local Notation ballform y r:=(@map_slice_ball_form R h2 n y r).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Local Notation hLeb:=(euclidean_lebesgue_is_measure R n).
Local Notation alpha:=(euclidean_unit_ball_volume R n).

(** Source for [slice_push_scale]: G#(a W) = a G#W for flat W, 4.1.14,
    p. 371 (linearity of the Lipschitz image), used in Federer 4.3.2,
    p. 440, for G#[T restricted (H o G)^# phi_rho].  Supporting
    lemma. *)
Lemma slice_push_scale d (a:R) (W:C d) (hW:flat d W) (haW:flat d (a*:W)):
  PushG d (a*:W) haW=a*:PushG d W hW.
Proof.
pose hL:=@flat_current_linear_combination R h2 N d U hU a W W hW hW.
have hD:flat d (a*:W+W-W) by rewrite addrK.
rewrite (@current_flat_lipschitz_pushforward_congruence R h2 N P d U V hU hV
  G hGImage hGLocal (a*:W) (a*:W+W-W) haW hD);last by rewrite addrK.
rewrite (@current_flat_lipschitz_pushforward_subtract R h2 N P d U V hU hV
  G hGImage hGLocal (a*:W+W) W hL hW hD).
by rewrite (@current_flat_lipschitz_pushforward_linear R h2 N P d U V hU hV
  G hGImage hGLocal a W W hW hW) addrK.
Qed.

(** Source for [slice_flat_member_combination]: F_(k,K)(U) is a vector
    space, 4.1.12, p. 368, used in Federer 4.3.2, p. 440.  Supporting
    lemma. *)
Lemma slice_flat_member_combination (K:smooth_compact_set hNX U) (a:R)
    (W1 W2:C k):
  FlatK k K W1->FlatK k K W2->FlatK k K (a*:W1-W2).
Proof.
move=>h1 h2';have hF:=@flat_current_space_laws R h2 N k U hU K.
have[w1 e1]:=subspace_representation_full hF h1.
have[w2 e2]:=subspace_representation_full hF h2'.
have e:@flat_current_inclusion R h2 N k U hU K (a*:w1-w2)=
    a*:@flat_current_inclusion R h2 N k U hU K w1-
    @flat_current_inclusion R h2 N k U hU K w2 by rewrite linearB linearZ.
rewrite e1 e2 in e;rewrite -e.
exact:(subspace_representation_member hF).
Qed.

(** Source for [slice_value_difference_image]: (A - B)(psi) = A(psi) -
    B(psi) for currents in V, 4.1.1, p. 345, used in Federer 4.3.2, p.
    440.  Supporting lemma. *)
Lemma slice_value_difference_image (A B:CV k) (psi:DV k):
  valueV k (A-B) psi=valueV k A psi-valueV k B psi.
Proof. by rewrite -!current_point_evaluation_values linearB. Qed.

(** Source for [slice_flat_member_scale]: F_(k,K)(U) is a vector space,
    4.1.12, p. 368, used in Federer 4.3.2, p. 440.  Supporting
    lemma. *)
Lemma slice_flat_member_scale (K:smooth_compact_set hNX U) (a:R) (W:C k):
  FlatK k K W->FlatK k K (a*:W).
Proof.
move=>hW;have hF:=@flat_current_space_laws R h2 N k U hU K.
have[w e1]:=subspace_representation_full hF hW.
have e:@flat_current_inclusion R h2 N k U hU K (a*:w)=
    a*:@flat_current_inclusion R h2 N k U hU K w by rewrite linearZ.
rewrite e1 in e;rewrite -e.
exact:(subspace_representation_member hF).
Qed.

(** Source for [slice_image_quotient_value]: G#[T restricted (H o G)^#
    phi_rho] = (G#T) restricted H^# phi_rho (first conclusion of (7))
    and the linearity of G#, Federer 4.3.2, p. 440, evaluated at a test
    form.  Supporting lemma. *)
Lemma slice_image_quotient_value (T:C (k+n)) (hT:flat (k+n) T)
    (hGT:flatV (k+n) (PushG (k+n) T hT)) (y:Y) (r:R)
    (hW:flat k (SF T hT (ballform y r)))
    (hQ:flat k ((alpha*r^+n)^-1*:SF T hT (ballform y r))) (Q:C k)
    (hZ:flat k Q)
    (hD:flat k ((alpha*r^+n)^-1*:SF T hT (ballform y r)-Q)) (psi:DV k):
  valueV k (quotH (PushG (k+n) T hT) hGT y r) psi-
    valueV k (PushG k Q hZ) psi=
  valueV k (PushG k ((alpha*r^+n)^-1*:SF T hT (ballform y r)-Q) hD) psi.
Proof.
have e:quotH (PushG (k+n) T hT) hGT y r-PushG k Q hZ=
    PushG k ((alpha*r^+n)^-1*:SF T hT (ballform y r)-Q) hD.
  rewrite /map_slice_ball_quotient -(@federer_4_3_2_7_contraction R h2 N P
    k U hU V hV G hGImage hGLocal n H hH T hT (ballform y r) hW hGT
    (map_slice_ball_form_baire h2 y r)) -(slice_push_scale hW hQ).
  by rewrite (@current_flat_lipschitz_pushforward_subtract R h2 N P k U V
    hU hV G hGImage hGLocal _ Q hQ hZ hD).
by rewrite -e slice_value_difference_image.
Qed.

(** Source for [slice_fine_bound]: a nonnegative extended real bounded
    by a real is real, used for the finite flat norms of Federer 4.3.2,
    p. 440.  Supporting lemma. *)
Lemma slice_fine_bound (x : \bar R) (c:R):
  (0<=x)%E->(x<=c%:E)%E->x=(fine x)%:E.
Proof.
move=>h0 h1;rewrite fineK // ge0_fin_numE //.
exact:(le_lt_trans h1 (ltry _)).
Qed.

Section SliceImageSliceRetract.
Variable K:smooth_compact_set hNX U.
Hypothesis hRet:@is_metric_lipschitz_neighbourhood_retract R XT U
  (smooth_compact_carrier K).
Local Notation FK d:=(@current_flat_norm R h2 N d U hU K).
Local Notation fK:=(@current_lipschitz_compact_image R N P U V hU G hGImage
  hGLocal K).
Local Notation FfK d:=(@current_flat_norm R h2 P d V hV fK).

(** Source for [slice_image_slice_retract]: "G#<T,H o G,y> = <G#T,H,y>
    for L^n almost all y", Federer 4.3.2 (7), p. 438, with the proof of
    p. 440, in the case where K is a Lipschitz neighbourhood retract in
    U, so that (5) applies to T in F_(m,K)(U), m = k + n.  Supporting
    lemma for federer_4_3_2_7_slice; the conclusion includes the
    flatness of <T,H o G,y> needed to form G#<T,H o G,y>. *)
Theorem slice_image_slice_retract (T:C (k+n)) (hTK:FlatK (k+n) K T)
    (hT:flat (k+n) T) (hGT:flatV (k+n) (PushG (k+n) T hT)):
  measure_almost_everywhere Leb [set y|exists hZ:flat k (sliceF T hT y),
    PushG k (sliceF T hT y) hZ=sliceH (PushG (k+n) T hT) hGT y].
Proof.
have hLf:=LipschitzConstant.laws
  (@norm_open_local_lipschitz_compact R X Y NX NY hNX hNY U f
    (smooth_compact_carrier K) hU fl (smooth_compact_is_compact K)
    (smooth_compact_in_domain K)).
pose hGK:=@norm_open_local_lipschitz_compact R X Z NX NZ hNX hNZ U G
  (smooth_compact_carrier K) hU hGLocal (smooth_compact_is_compact K)
  (smooth_compact_in_domain K).
pose LG:=LipschitzConstant.value hGK.
have hLG:=LipschitzConstant.laws hGK.
have[g0 [_ _ _ hlim]]:=@federer_4_3_2_5 R h2 N n k U hU K f fl _ hLf T hTK
  hT hRet.
have h4:=@federer_4_3_2_4 R h2 N n U hU f fl K _ hLf k T hTK hT.
apply:(measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb h4 hlim))=>y [[_ hZK] [hbd hto0]].
have hZ:flat k (sliceF T hT y) by exists K.
exists hZ;apply/esym;apply:map_slice_at_eq=>psi e he.
pose B:=@current_flat_test_seminorm R h2 P k V hV fK psi.
have hB:0<=B.
  exact:(real_seminorm_nonnegative
    (@current_flat_test_is_seminorm R h2 P k V hV fK)).
have hcG:=current_lipschitz_flat_coefficient_nonnegative k
  (least_metric_lipschitz_bound hLG).1.
pose q:=current_lipschitz_flat_coefficient k LG*B.
have hq:0<=q by rewrite mulr_ge0.
pose e':=e/(q+1).
have hq1:0<q+1 by apply:(lt_le_trans ltr01);rewrite lerDr.
have he':0<e' by rewrite divr_gt0.
have hqe:q*e'<e.
  have he'e:e'*(q+1)=e by rewrite divfK // gt_eqF.
  by rewrite -he'e mulrDr mulr1 mulrC ltrDl.
have[d [hd hD]]:=hto0 e' he'.
exists d;split=>// r hr hrd;cbv beta.
have[J [hJ hFJ]]:=hbd r hr.
have hJe:=hD r J hr hrd hJ.
have hWK:=@federer_4_3_1_flat R h2 N n U hU f fl k K T hT (ballform y r)
  (map_slice_ball_form_baire h2 y r) hTK.
have hW:flat k (SF T hT (ballform y r)) by exists K.
have hQK:=slice_flat_member_scale (alpha*r^+n)^-1 hWK.
have hDK:=slice_flat_member_combination (alpha*r^+n)^-1 hWK hZK.
have hQ:flat k ((alpha*r^+n)^-1*:SF T hT (ballform y r)) by exists K.
have hDf:flat k ((alpha*r^+n)^-1*:SF T hT (ballform y r)-sliceF T hT y).
  by exists K.
rewrite (@slice_image_quotient_value T hT hGT y r hW hQ (sliceF T hT y) hZ
  hDf psi).
have hFD:(FK k ((alpha*r^+n)^-1*:SF T hT (ballform y r)-sliceF T hT y)<
    e'%:E)%E.
  by apply:slice_flat_norm_swap;apply:(le_lt_trans hFJ);rewrite lte_fin.
have hD0:(0<=FK k ((alpha*r^+n)^-1*:SF T hT (ballform y r)-
    sliceF T hT y))%E by exact:current_flat_dual_nonnegative.
have hDfin:=slice_fine_bound hD0 (ltW hFD).
have hbound:=@current_flat_lipschitz_pushforward_flat_bound R h2 N P k U V
  hU hV G hGImage hGLocal K LG hLG _ hDf hDK.
rewrite hDfin -EFinM in hbound;rewrite hDfin lte_fin in hFD.
have hP0:(0<=FfK k (PushG k ((alpha*r^+n)^-1*:SF T hT (ballform y r)-
    sliceF T hT y) hDf))%E by exact:current_flat_dual_nonnegative.
have hPfin:=slice_fine_bound hP0 hbound.
have hval:=current_flat_dual_finite_bound hPfin psi.
rewrite hPfin lee_fin in hbound.
apply:(le_lt_trans hval);apply:(le_lt_trans _ hqe).
apply:(le_trans (ler_wpM2r hB hbound)).
by rewrite /q mulrAC;apply:ler_wpM2l;[rewrite mulr_ge0|exact:ltW].
Qed.

End SliceImageSliceRetract.

(** Source for [federer_4_3_2_7_slice]: "G#<T,H o G,y> = <G#T,H,y> for
    L^n almost all y", Federer 4.3.2 (7), p. 438, with the proof of p.
    440, for T in F_(m,K)(U), m = k + n, K compact as in 4.3.1.  Direct
    formalisation; recorded proof detail: K lies in a compact Lipschitz
    neighbourhood retract L in U (4.1.29, p. 387), F_(m,K)(U) c
    F_(m,L)(U) (4.1.12, p. 368), and slice_image_slice_retract applies
    to L.  The flatness of G#T is a hypothesis (file header). *)
Theorem federer_4_3_2_7_slice (K:smooth_compact_set hNX U) (T:C (k+n))
    (hTK:FlatK (k+n) K T) (hT:flat (k+n) T)
    (hGT:flatV (k+n) (PushG (k+n) T hT)):
  measure_almost_everywhere Leb [set y|exists hZ:flat k (sliceF T hT y),
    PushG k (sliceF T hT y) hZ=sliceH (PushG (k+n) T hT) hGT y].
Proof.
have[L [hKL hRet]]:=compact_lipschitz_retract_enlargement hU K.
have hKL':smooth_compact_carrier K `<=` smooth_compact_carrier L.
  move=>x /hKL /(@norm_domain_interior_neighbourhood R X NX hNX _ x).1.
  exact:nbhs_singleton.
exact:(@slice_image_slice_retract L hRet T
  (@flat_current_compact_monotone R h2 N (k+n) U hU K L hKL' T hTK) hT hGT).
Qed.

End SliceImageSlice.
