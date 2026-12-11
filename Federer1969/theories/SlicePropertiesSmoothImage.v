(** Federer (1969), 4.3.2 (7), pp. 438 and 440: the first conclusion
    G#[T restricted (H o G)^# (Phi ^ Omega)] = (G#T) restricted
    H^# (Phi ^ Omega) in the case of a map G of class infinity.
    "The first conclusion of (7) is trivial in case G, H, Phi are of
    class infinity, and may be extended to the general case by
    approximation", Federer 4.3.2, p. 440.
    This file proves the identity when G : U -> V has class infinity
    and is locally Lipschitzian, while H : V -> R^n is only locally
    Lipschitzian and Phi ^ Omega is replaced by an arbitrary bounded
    Baire n-form phi on R^n (map_slice_form_contraction of 4.3.1).
    Proof detail supplied: on a test form psi of V the left side is
    [T restricted f^# phi](chi), f = H o G, for a test form chi of U
    agreeing with G^# psi near spt T (4.1.7, p. 359); T restricted chi
    = T restricted G^# psi, G#(T restricted G^# psi) = (G#T)
    restricted psi (4.1.7, p. 359) and H#(G#Q) = (H o G)#Q (4.1.14,
    p. 371) identify both sides with (-1)^(n k) times the action of
    phi on f#(T restricted chi). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom ModuleQuotient RealNormUP NormMetric
  NormDifferentialUP NormDifferentialLocal NormDifferentialLipschitzBound
  NormOpenDomainLaws NormRegularity NormClassOneUP
  NormLocalLipschitzScalarProduct NormClassZeroArithmetic
  NormBoundedLinearTopology InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanHomOperator HomSpaceTopology EuclideanLebesgueDimensions
  MeasureAlmostUP MeasureAlmostBasic Rademacher LipschitzUP SmoothCompactSet
  SmoothTestSpaces CurrentDomain CurrentSpaces CurrentEvaluation
  CurrentCoefficientNorms CurrentContraction CurrentContractionSupport
  CurrentMassUP CurrentMassSealed CurrentMassBasic CurrentMassDegreeTransport
  CurrentDegreeTransport CurrentBoundary NormalCurrentsUP
  NormalCurrentDegreeTransport NormalCurrentFiniteMass FlatCurrentsUP
  FlatCurrentClosure FlatCurrentFinite CurrentFlatNorm
  CurrentFlatFiniteArithmetic CurrentSliceFlatLength ExtendedRealOrderTopology
  CurrentMapDifferential CurrentMapDifferentialNormContinuity
  CurrentCompactMajorantApproximationUP CurrentCompactSmoothApproximation
  CurrentLipschitzCompactPlateau EuclideanLocalLipschitzCompactSupport
  CurrentApproximationOpenRestriction
  CurrentFlatSupportNeighbourhoodRestriction
  CurrentFlatLipschitzSourceNeighbourhood
  CurrentLipschitzPushforwardExtensional CurrentFlatLipschitzPushforwardSealed
  AlternatingForms MapSliceTopAction MapSliceImage MapSliceCurrent
  MapSliceContinuity MapSliceHomotopyFlat MapSliceSmoothFlat
  CurrentTestFormProduct SmoothCurrentFormProduct CurrentProperSupport
  CurrentProperSupportRestriction CurrentProperPullbackTests
  CurrentPushforwardUP CurrentPushforwardSealed SmoothFormPullbackSealed
  SmoothFormPullbackProduct SmoothTestEvaluation CurrentCompactMapProper
  CurrentCompactPushforwardAlgebra CurrentPushforwardDataIndependence
  CurrentLipschitzCompactImage CurrentCompactLipschitzPushforwardSmooth
  MetricLocalLipschitzComposition CurrentOpenRestriction
  CurrentSupportGeometry CurrentFlatCompactMonotone CurrentFlatOpenRestriction
  CurrentCompactSmoothApproximationUP
  CurrentCompactSmoothApproximationOriginal
  CurrentNestedSmoothDomainRefinement CurrentCompactLipschitzCompositionLimit
  CurrentFlatLipschitzPushforwardBasic CurrentFlatLipschitzProofIndependence
  CurrentFlatLipschitzTargetNeighbourhood SmoothFunctionTopology
  SmoothFunctionSeminormFamily SmoothDerivativeSeminormUP
  CurrentPointEvaluation CurrentGlobalComassBound
  CurrentTestExteriorDerivative CurrentFlatFormSeminormLaws
  CurrentFlatDualSeminormSealed CurrentFlatDualSeminormBasic
  CurrentFlatFiniteSupport MapSliceMassBound MapSliceFlatBound
  CurrentProperOnContainingSet CurrentCompactContainingProper Bilinear
  AlternatingZero CurrentConstantFields CurrentCompactSmoothValue
  SmoothFunctionSpaceUP SmoothFunctionSpaceLaws SmoothFunctionDerivativesUP
  SmoothFunctionSupport SmoothLocalAgreementSeminorm
  SmoothDualFunctionalSupport FunctionalSupportUP NormOpenTopology
  SmoothTestTopology ContinuousRealDual ContinuousRealDualTranspose
  OpenFamilyTopologyUP CurrentPushforwardProjection
  CurrentFlatSmoothPushforward CurrentFlatLipschitzComposition
  CurrentCompactSmoothAgreement FlatCurrentSmoothContraction MapSliceSupport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceSmoothImage.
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
Local Notation Full:=(fun _:Y=>True).
Local Notation hFull:=(fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable V:set Z.
Hypothesis hV:forall z,V z->norm_domain_interior NZ V z.
Variables (G:X->Z) (H:Z->Y).
Hypothesis hGImage:forall x,U x->V (G x).
Hypothesis hGLocal:@is_locally_metric_lipschitz R XT ZT U G.
Hypothesis hHLocal:@is_locally_metric_lipschitz R ZT YT V H.
Hypothesis hG:norm_class_all_orders hNX hNZ U G.
Local Notation hFullImage:=(fun (z:Z) (_:V z)=>I).
Local Notation f:=(fun x:X=>H (G x)).
Local Notation hFLocal:=(@metric_local_lipschitz_composition R XT ZT YT U V
  G H hGImage hGLocal hHLocal).
Local Notation A:=(A_m Y R^o n).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation CV d:=(@current_space R h2 P V hV d).
Local Notation flat d:=(@is_flat_current R h2 N d U hU).
Local Notation flatV d:=(@is_flat_current R h2 P d V hV).
Local Notation hEV d:=(@current_smooth_space_laws R h2 P V hV d).
Local Notation hEU d:=(@current_smooth_space_laws R h2 N U hU d).
Local Notation incV d:=(smooth_test_inclusion (hEV d)).
Local Notation incU d:=(smooth_test_inclusion (hEU d)).
Local Notation pull d:=(@SmoothFormPullback.operator R h2 N P d U V hU hV G
  hGImage hG).
Local Notation PushG d T hT:=(@CurrentFlatLipschitzPushforward.value
  R h2 N P d U V hU hV G hGImage hGLocal T hT).
Local Notation PushH d T hT:=(@CurrentFlatLipschitzPushforward.value
  R h2 P n d V Full hV hFull H hFullImage hHLocal T hT).
Local Notation PushF d T hT:=(@CurrentFlatLipschitzPushforward.value
  R h2 N n d U Full hU hFull f (fun (x:X) (_:U x)=>I) hFLocal T hT).
Local Notation SF T hT phi:=(@map_slice_form_contraction R h2 N n k U hU
  f hFLocal T hT phi).
Local Notation SH T hT phi:=(@map_slice_form_contraction R h2 P n k V hV
  H hHLocal T hT phi).
Local Notation spt d:=(@current_support R h2 N U hU d).

(** Source for [slice_contraction_agreement]: "T restricted phi"
    depends only on phi near spt T, Federer 4.1.7, pp. 355-356, with the
    support theorem of 4.1.1, p. 344.  Supporting lemma for 4.3.2 (7),
    p. 440: smooth forms agreeing on an open neighbourhood of the
    compact support of T give the same contraction. *)
Lemma slice_contraction_agreement d (T:C (d+n))
    (alpha beta:@current_smooth_space R h2 N U hU d) (W:set X):
  @compact XT [set x:XT|spt (d+n) T x]->@open XT W->spt (d+n) T `<=` W->
  W `<=` U->
  (forall x,W x->@current_smooth_value R h2 N U hU d alpha x=
    @current_smooth_value R h2 N U hU d beta x)->
  @current_contraction R h2 N d n U hU alpha T=
    @current_contraction R h2 N d n U hU beta T.
Proof.
move=>hCompact hW hTW hWU hAgree.
apply:(@current_values_extensional R h2 N n U hU)=>eta.
rewrite !(@current_contraction_evaluation R h2 N d n U hU).
set a:=@current_test_form_product R h2 N d n U hU alpha eta.
set b:=@current_test_form_product R h2 N d n U hU beta eta.
rewrite -(@current_compact_smooth_test_value R h2 N (d+n) U hU T hCompact a).
apply:(@current_compact_near_support_smooth_value R h2 N (d+n) U hU T
  hCompact (incU (d+n) a) b W hW hTW)=>x hx.
have ha:=@current_test_form_product_values R h2 N d n U hU alpha eta x
  (hWU x hx).
have hb:=@current_test_form_product_values R h2 N d n U hU beta eta x
  (hWU x hx).
rewrite (hAgree x hx) in ha.
exact:(eq_trans ha (esym hb)).
Qed.

(** Source for [slice_image_contraction_smooth]: "The first conclusion
    of (7) is trivial in case G, H, Phi are of class infinity", Federer
    4.3.2, p. 440, for G#[T restricted (H o G)^# (Phi ^ Omega)] =
    (G#T) restricted H^# (Phi ^ Omega) of 4.3.2 (7), p. 438.
    Supporting lemma: the case of G of class infinity, H locally
    Lipschitzian, phi any bounded Baire n-form, T in F_m(U). *)
Lemma slice_image_contraction_smooth (T:C (k+n)) (hT:flat (k+n) T)
    (phi:Y->A) (hS:flat k (SF T hT phi))
    (hGT:flatV (k+n) (PushG (k+n) T hT)):
  is_map_slice_bounded_baire_form h2 phi->
  PushG k (SF T hT phi) hS=SH (PushG (k+n) T hT) hGT phi.
Proof.
move=>hPhi.
have[K hK]:=hT.
have hTK:=@flat_current_supported_support R h2 N (k+n) U hU K T hK.
have hTc:=@current_support_compact_bound R h2 N (k+n) U hU K T hTK.
have hTP:=@current_compact_map_proper R h2 N P (k+n) U V hU T G hGImage
  (norm_class_continuous (hG 0%N)) hTc.
have hST:spt k (SF T hT phi) `<=` spt (k+n) T.
  move=>x hx.
  exact:((@federer_4_3_1_support R h2 N n k U hU f hFLocal T hT phi hPhi)
    x hx).2.
have hSc:=@current_support_compact_bound R h2 N k U hU K (SF T hT phi)
  (fun x hx=>hTK x (hST x hx)).
have hSP:=@current_compact_map_proper R h2 N P k U V hU (SF T hT phi) G
  hGImage (norm_class_continuous (hG 0%N)) hSc.
apply:(@current_values_extensional R h2 P k V hV)=>psi.
rewrite (@map_slice_form_contraction_value R h2 P n k V hV H hHLocal _ hGT
  phi hPhi psi).
rewrite (@current_flat_lipschitz_pushforward_smooth R h2 N P k U V hU hV G
  hGImage hGLocal _ hS hG hSP).
have[KV hKV]:=smooth_test_support_bound (hEV k) psi.
have[Q [_ [W [hW [hTW [hWU hAgree]]]]]]:=@current_proper_pullback_tests
  R h2 N P k (k+n) U V hU hV T G hGImage hG hTP KV.
pose chi:=Q (incV k psi).
have hChi x:W x->@current_test_value R h2 N U hU k chi x=
    @current_smooth_value R h2 N U hU k (pull k (incV k psi)) x.
  exact:hAgree (incV k psi) hKV x.
have hRepl:@is_current_pullback_test_replacement R h2 N P k U V hU hV
    (SF T hT phi) G hGImage hG psi chi.
  exists W;split;first exact:hW.
  split;first by move=>x hx;exact:hTW x (hST x hx).
  by split;[exact:hWU|exact:hChi].
rewrite (@CurrentPushforward.laws R h2 N P k U V hU hV (SF T hT phi) G
  hGImage hG hSP psi chi hRepl).
rewrite (@map_slice_form_contraction_value R h2 N n k U hU f hFLocal T hT
  phi hPhi chi).
rewrite /map_slice_functional.
suff->:@map_slice_image R h2 N n k U hU f hFLocal T hT chi=
    @map_slice_image R h2 P n k V hV H hHLocal _ hGT psi by [].
rewrite /map_slice_image.
pose B:=@current_contraction R h2 N k n U hU (pull k (incV k psi)) T.
have hBK:=@flat_current_smooth_contraction_supported R h2 N k n U hU K
  (pull k (incV k psi)) T hK.
have hB:flat n B:=ex_intro _ K hBK.
have hChiB:@current_contraction R h2 N k n U hU (incU k chi) T=B.
  apply:(slice_contraction_agreement hTc hW hTW hWU)=>x hx.
  exact:hChi x hx.
have hProj:=@current_pushforward_smooth_projection R h2 N P k n U V hU hV T
  G hGImage hG hTP (incV k psi).
have hGB:PushG n B hB=@current_contraction R h2 P k n V hV (incV k psi)
    (PushG (k+n) T hT).
  rewrite (@current_flat_lipschitz_pushforward_smooth R h2 N P n U V hU hV G
    hGImage hGLocal B hB hG (@current_pushforward_smooth_contraction_proper
    R h2 N P k n U V hU hV T G hGImage hG hTP (incV k psi))) /B hProj.
  by rewrite (@current_flat_lipschitz_pushforward_smooth R h2 N P (k+n) U V
    hU hV G hGImage hGLocal T hT hG hTP).
have hComp:=@current_flat_lipschitz_pushforward_composition R h2 N P n n U V
  Full hU hV hFull G H hGImage hFullImage hGLocal hHLocal B hB.
rewrite (@current_flat_lipschitz_pushforward_congruence R h2 N n n U Full hU
  hFull f (fun (x:X) (_:U x)=>I) hFLocal _ B _ hB hChiB).
rewrite hComp.
exact:(@current_flat_lipschitz_pushforward_congruence R h2 P n n V Full hV
  hFull H hFullImage hHLocal _ _ _ _ hGB).
Qed.

End SliceSmoothImage.
