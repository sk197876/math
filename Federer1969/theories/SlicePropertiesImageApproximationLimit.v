(** Federer (1969), 4.3.2 (7), pp. 438 and 440: the approximation step
    of the first conclusion G#[T restricted (H o G)^# (Phi ^ Omega)] =
    (G#T) restricted H^# (Phi ^ Omega), "may be extended to the general
    case by approximation", 4.3.2, p. 440.  Here G_i are the smooth
    approximants of G on W (4.1.14, p. 370) and E is a compact subset
    of V whose interior contains G(K).  Proof detail supplied: the
    class-infinity case (SlicePropertiesSmoothImage) on W gives
    G_i#[(T|W) restricted (H o G_i)^# phi] =
    (G_i#(T|W)) restricted H^# phi, whose right side tends to
    (G#T) restricted H^# phi in F_E (previous file).  The left side
    differs from G_i#[(T restricted f^# phi)|W], which tends to
    G#(T restricted f^# phi) in F_E, by G_i#(D_i|W) where
    F_K(D_i) -> 0 is a hypothesis here (supplied in the next file by
    the limit of 4.3.1, p. 437); F_E(G_i#(D_i|W)) <=
    c(Lip(G_i|K)) F_K(D_i) by the estimate of 4.1.14, p. 371, with
    Lip(G_i|K) <= L.  Flat limits are unique. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import AlternatingForms AlternatingZero Bilinear 
  ContinuousRealDual ContinuousRealDualTranspose 
  CurrentApproximationOpenRestriction CurrentBoundary CurrentCoefficientNorms 
  CurrentCompactContainingProper CurrentCompactLipschitzCompositionLimit 
  CurrentCompactLipschitzPushforwardSmooth 
  CurrentCompactMajorantApproximationUP CurrentCompactMapProper 
  CurrentCompactPushforwardAlgebra CurrentCompactSmoothAgreement 
  CurrentCompactSmoothApproximation CurrentCompactSmoothApproximationOriginal 
  CurrentCompactSmoothApproximationUP CurrentCompactSmoothValue 
  CurrentConstantFields CurrentContraction CurrentContractionSupport 
  CurrentDegreeTransport CurrentDomain CurrentEvaluation 
  CurrentFlatCompactMonotone CurrentFlatDualSeminormBasic 
  CurrentFlatDualSeminormSealed CurrentFlatFiniteArithmetic 
  CurrentFlatFiniteSupport CurrentFlatFormSeminormLaws 
  CurrentFlatLipschitzComposition CurrentFlatLipschitzProofIndependence 
  CurrentFlatLipschitzPushforwardBasic CurrentFlatLipschitzPushforwardSealed 
  CurrentFlatLipschitzSourceNeighbourhood 
  CurrentFlatLipschitzTargetNeighbourhood CurrentFlatNorm 
  CurrentFlatOpenRestriction CurrentFlatSmoothPushforward 
  CurrentFlatSupportNeighbourhoodRestriction CurrentGlobalComassBound 
  CurrentLipschitzCompactImage CurrentLipschitzCompactPlateau 
  CurrentLipschitzPushforwardExtensional CurrentMapDifferential 
  CurrentMapDifferentialNormContinuity CurrentMassBasic 
  CurrentMassDegreeTransport CurrentMassSealed CurrentMassUP 
  CurrentNestedSmoothDomainRefinement CurrentOpenRestriction 
  CurrentPointEvaluation CurrentProperOnContainingSet 
  CurrentProperPullbackTests CurrentProperSupport 
  CurrentProperSupportRestriction CurrentPushforwardDataIndependence 
  CurrentPushforwardProjection CurrentPushforwardSealed CurrentPushforwardUP 
  CurrentSliceFlatLength CurrentSpaces CurrentSupportGeometry 
  CurrentTestExteriorDerivative CurrentTestFormProduct EuclideanHomOperator 
  EuclideanInnerProduct EuclideanLebesgueDimensions 
  EuclideanLocalLipschitzCompactSupport ExtendedRealOrderTopology 
  FiniteCoordinates FlatCurrentClosure FlatCurrentFinite 
  FlatCurrentSmoothContraction FlatCurrentsUP FunctionalSupportUP 
  GrassmannAbbreviations HilbertFormCompactness Hom HomSpaceTopology 
  InnerMetric InnerNorm LipschitzConstant LipschitzUP MapSliceContinuity 
  MapSliceCurrent MapSliceFlatBound MapSliceHomotopyFlat MapSliceImage 
  MapSliceMassBound MapSliceSmoothFlat MapSliceSmoothLimit MapSliceSupport 
  MapSliceTopAction MeasureAlmostBasic MeasureAlmostUP 
  MetricLocalLipschitzComposition ModuleQuotient NormalCurrentDegreeTransport 
  NormalCurrentFiniteMass NormalCurrentsUP NormBoundedLinearTopology 
  NormClassOneUP NormClassZeroArithmetic NormDifferentialLipschitzBound 
  NormDifferentialLocal NormDifferentialUP NormLocalLipschitzScalarProduct 
  NormMetric NormOpenDomainLaws NormOpenTopology NormRegularity 
  OpenFamilyTopologyUP OpenLocalLipschitzCompact Rademacher RealNormUP 
  SmoothCompactSet SmoothCurrentFormProduct SmoothDerivativeSeminormUP 
  SmoothDualFunctionalSupport SmoothFormPullbackProduct 
  SmoothFormPullbackSealed SmoothFunctionDerivativesUP 
  SmoothFunctionSeminormFamily SmoothFunctionSpaceLaws SmoothFunctionSpaceUP 
  SmoothFunctionSupport SmoothFunctionTopology SmoothLocalAgreementSeminorm 
  SmoothTestEvaluation SmoothTestSpaces SmoothTestTopology 
  CurrentSmoothApproximationCompactImage 
  CurrentCompactLipschitzPushforwardFlatBound 
  CurrentLipschitzFlatCoefficientMonotone CurrentLipschitzFlatCoefficient 
  CurrentFlatSequenceLimits CurrentFlatSequenceComparison 
  CurrentFlatSequenceLimitUP SmoothCompactNeighbourhoods 
  CurrentSmoothApproximationUP CurrentFlatLipschitzPushforwardUP
  CurrentCompactLipschitzImageChosenApproximation
  CurrentCompactLipschitzPushforwardSealed 
  CurrentCompactLipschitzPushforwardUP.
From Federer Require Import SlicePropertiesSmoothImage
  SlicePropertiesImageApproximation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [slice_half_lt]: elementary arithmetic for the epsilon
    choice in the approximation of Federer 4.3.2, p. 440.  Supporting
    lemma. *)
Lemma slice_half_lt (R:realType) (e:R):0<e->e/2<e.
Proof. by move=>he;lra. Qed.

Section SliceImageApproximationLimit.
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
Variables (G:X->Z) (H:Z->Y).
Hypothesis hGImage:forall x,U x->V (G x).
Arguments hGImage : clear implicits.
Hypothesis hGLocal:@is_locally_metric_lipschitz R XT ZT U G.
Hypothesis hHLocal:@is_locally_metric_lipschitz R ZT YT V H.
Local Notation f:=(fun x:X=>H (G x)).
Local Notation hFLocal:=(@metric_local_lipschitz_composition R XT ZT YT U V
  G H hGImage hGLocal hHLocal).
Variable K:smooth_compact_set hNX U.
Variables (L:R) (W:set X) (gs:nat->X->Z).
Hypothesis hApprox:@is_current_compact_smooth_approximation R N P U V K G L
  W gs.
Local Notation hW:=(current_compact_smooth_domain_open hApprox).
Local Notation hWU:=(current_compact_smooth_domain_in_domain hApprox).
Local Notation hKW:=(current_compact_smooth_domain_contains hApprox).
Local Notation KW:=(@current_compact_index_in_open R N U W K hKW).
Local Notation hGs:=(current_compact_smooth_original_approximation hApprox).
Local Notation img i:=(current_smooth_approximation_image hGs i).
Local Notation cls i:=(current_smooth_approximation_class hGs i).
Local Notation wl i:=(map_slice_smooth_local_lipschitz (cls i)).
Local Notation wc i:=(@metric_local_lipschitz_composition R XT ZT YT W V
  (gs i) H (img i) (wl i) hHLocal).
Local Notation wf:=(@metric_local_lipschitz_domain_restriction R XT YT U W
  f hWU hFLocal).
Local Notation A:=(A_m Y R^o n).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation CW d:=(@current_space R h2 N W hW d).
Local Notation CV d:=(@current_space R h2 P V hV d).
Local Notation flat d:=(@is_flat_current R h2 N d U hU).
Local Notation flatW d:=(@is_flat_current R h2 N d W hW).
Local Notation flatV d:=(@is_flat_current R h2 P d V hV).
Local Notation FlatK d:=(@is_flat_current_supported_in R h2 N d U hU K).
Local Notation FlatKW d:=(@is_flat_current_supported_in R h2 N d W hW KW).
Local Notation FlatE d E:=(@is_flat_current_supported_in R h2 P d V hV E).
Local Notation FKW d:=(@current_flat_norm R h2 N d W hW KW).
Local Notation FE d E:=(@current_flat_norm R h2 P d V hV E).
Local Notation LimitE d E:=(@is_current_flat_sequence_limit R h2 P d V hV E).
Local Notation Res d:=(@current_open_restriction R h2 N d W U hW hU hWU).
Local Notation PushG d T hT:=(@CurrentFlatLipschitzPushforward.value
  R h2 N P d U V hU hV G hGImage hGLocal T hT).
Local Notation PushI i d T hT:=(@CurrentFlatLipschitzPushforward.value
  R h2 N P d W V hW hV (gs i) (img i) (wl i) T hT).
Local Notation hPushI i d T hT:=((@CurrentFlatLipschitzPushforward.laws
  R h2 N P d W V hW hV (gs i) (img i) (wl i) T hT).1).
Local Notation Smooth i d Q hQK:=(@current_compact_map_pushforward R h2 N P
  W V hW hV (gs i) (img i) (cls i) d Q
  (@flat_supported_current_compact R h2 N d W hW KW Q hQK)).
Local Notation SF T hT phi:=(@map_slice_form_contraction R h2 N n k U hU
  f hFLocal T hT phi).
Local Notation SW g wg T hT phi:=(@map_slice_form_contraction R h2 N n k W
  hW g wg T hT phi).
Local Notation SH T hT phi:=(@map_slice_form_contraction R h2 P n k V hV
  H hHLocal T hT phi).

Variable E:smooth_compact_set hNZ V.
Hypothesis hInterior:forall x,smooth_compact_carrier K x->
  norm_domain_interior NZ (smooth_compact_carrier E) (G x).
Arguments hInterior : clear implicits.
Local Notation fKi i:=(@current_lipschitz_compact_image R N P W V hW (gs i)
  (img i) (wl i) KW).
Local Notation fK:=(@current_lipschitz_compact_image R N P U V hU G
  hGImage hGLocal K).

Local Notation FK d:=(@current_flat_norm R h2 N d U hU K).
Local Notation SWi i T hTW phi:=(SW (fun x:X=>H (gs i x)) (wc i)
  (Res (k+n) T) hTW phi).
Local Notation coef:=(current_lipschitz_flat_coefficient k L).

(** Source for [slice_approximation_push_close]: F_E(G_i#(D|W)) <=
    c(L) F_K(D) when G_i(K) c E, by the flat estimate of the Lipschitz
    image, Federer 4.1.14, p. 371, with Lip(G_i|K) <= L (4.1.14,
    p. 370).  Supporting lemma for 4.3.2 (7), p. 440. *)
Lemma slice_approximation_push_close i (D:C k) (hDK:FlatK k D)
    (hD:flatW k (Res k D)) (e:R):
  (forall x,smooth_compact_carrier K x->smooth_compact_carrier E (gs i x))->
  0<=e->(FK k D<=e%:E)%E->(FE k E (PushI i k (Res k D) hD)<=(coef*e)%:E)%E.
Proof.
move=>hiE he hDe.
pose hRK:=@flat_current_open_restriction R h2 N k U W hU hW hWU K hKW D hDK.
have hLoc:=@norm_open_local_lipschitz_compact R X Z NX NZ hNX hNZ W (gs i)
  (smooth_compact_carrier KW) hW (wl i) (smooth_compact_is_compact KW)
  (smooth_compact_in_domain KW).
pose Li:=metric_lipschitz_constant hLoc.
have hLeast:=metric_lipschitz_constant_specification hLoc.
have hLi0:0<=Li:=(least_metric_lipschitz_bound hLeast).1.
have hL0:0<=L:=current_compact_smooth_bound_nonnegative hApprox.
have hLiL:Li<=L.
  apply:(least_metric_lipschitz_minimal hLeast).
  have[_ hb]:=current_compact_smooth_lipschitz hApprox i.
  by split=>// x y hx hy;apply:hb;apply:hKW.
have hKL:smooth_compact_carrier (fKi i) `<=` smooth_compact_carrier E.
  by rewrite current_lipschitz_compact_image_carrier=>y [x hx <-];exact:hiE.
have hB:=@current_flat_lipschitz_pushforward_flat_bound R h2 N P k W V hW hV
  (gs i) (img i) (wl i) KW Li hLeast (Res k D) hD hRK.
have hM:=@current_flat_compact_monotone R h2 P k V hV (fKi i) E hKL
  (PushI i k (Res k D) hD).
have hR:=@current_open_restriction_flat_norm_le R h2 N k U W hU hW hWU K hKW D.
have hC:=current_lipschitz_flat_coefficient_monotone k hLi0 hL0 hLiL.
have hC0:=current_lipschitz_flat_coefficient_nonnegative k hLi0.
apply:le_trans hM _;apply:le_trans hB _.
have hC0E:(0<=(current_lipschitz_flat_coefficient k Li)%:E)%E.
  by rewrite lee_fin.
apply:le_trans (lee_wpmul2l hC0E (le_trans hR hDe)) _.
by rewrite -EFinM lee_fin;apply:ler_wpM2r.
Qed.

(** Source for [slice_approximation_image_contraction]: "may be extended
    to the general case by approximation", Federer 4.3.2, p. 440, for
    the first conclusion of (7): with D_i in F_K, F_K(D_i) -> 0 and
    (T|W) restricted (H o G_i)^# phi = (T restricted f^# phi)|W -
    D_i|W, G#(T restricted f^# phi) = (G#T) restricted H^# phi.
    Supporting theorem (approximation step). *)
Theorem slice_approximation_image_contraction (T:C (k+n)) (hT:flat (k+n) T)
    (hTK:FlatK (k+n) T) (phi:Y->A) (hS:flat k (SF T hT phi))
    (hGT:flatV (k+n) (PushG (k+n) T hT)) (Ds:nat->C k):
  is_map_slice_bounded_baire_form h2 phi->(forall i,FlatK k (Ds i))->
  (forall i (hTW:flatW (k+n) (Res (k+n) T)),
    SWi i T hTW phi=Res k (SF T hT phi)-Res k (Ds i))->
  (forall eps:R,0<eps->exists I:nat,forall i,(I<=i)%N->
    (FK k (Ds i)<eps%:E)%E)->
  PushG k (SF T hT phi) hS=SH (PushG (k+n) T hT) hGT phi.
Proof.
move=>hPhi hDsK hDs hDs0.
pose hTWK:=@flat_current_open_restriction R h2 N (k+n) U W hU hW hWU K hKW
  T hTK.
have hTW:flatW (k+n) (Res (k+n) T):=ex_intro _ KW hTWK.
have hu:forall i,flatW k (SWi i T hTW phi).
  move=>i;exists KW.
  exact:(@federer_4_3_1_flat R h2 N n W hW _ (wc i) k KW (Res (k+n) T) hTW
    phi hPhi hTWK).
have hQ:forall i,flatV (k+n) (PushI i (k+n) (Res (k+n) T) hTW).
  move=>i;exists (fKi i).
  rewrite (@CurrentFlatLipschitzPushforward.compact_value R h2 N P (k+n) W V
    hW hV (gs i) (img i) (wl i) (Res (k+n) T) hTW KW hTWK).
  exact:(@CurrentCompactLipschitzPushforward.laws R h2 N P (k+n) W V hW hV
    (gs i) (img i) (wl i) KW (Res (k+n) T) hTWK).1.
have hEq:(fun i=>PushI i k (SWi i T hTW phi) (hu i))=
    (fun i=>SH (PushI i (k+n) (Res (k+n) T) hTW) (hQ i) phi).
  apply:funext=>i.
  exact:(@slice_image_contraction_smooth R h2 N P n k W hW V hV (gs i) H
    (img i) (wl i) hHLocal (cls i) (Res (k+n) T) hTW phi (hu i) (hQ i) hPhi).
have hR:=slice_approximation_contraction_limit hHLocal hInterior hTK hGT hQ
  hPhi.
rewrite -hEq in hR.
have hSK:=@federer_4_3_1_flat R h2 N n U hU f hFLocal k K T hT phi hPhi hTK.
pose hSWK:=@flat_current_open_restriction R h2 N k U W hU hW hWU K hKW _
  hSK.
have hSW:flatW k (Res k (SF T hT phi)):=ex_intro _ KW hSWK.
have hv:=slice_approximation_push_limit hV hGImage hGLocal hInterior hS hSK
  hSW.
have hL:LimitE k E (fun i=>PushI i k (SWi i T hTW phi) (hu i))
    (PushG k (SF T hT phi) hS).
  apply:(current_flat_sequence_limit_compare hv)=>eps hEps.
  have hL0:0<=coef:=current_lipschitz_flat_coefficient_nonnegative k
    (current_compact_smooth_bound_nonnegative hApprox).
  have hq:0<eps/(coef+1) by apply:divr_gt0=>//;lra.
  have hc:0<eps/(coef+1)/2 by apply:divr_gt0.
  have[I1 hI1]:=hDs0 _ hc.
  have[I0 hI0]:=slice_approximation_eventual_image hGImage hGLocal hApprox
    hInterior.
  exists (I0+I1)=>i hi.
  have hD:flatW k (Res k (Ds i)).
    exists KW;exact:(@flat_current_open_restriction R h2 N k U W hU hW hWU K
      hKW _ (hDsK i)).
  have hE:Res k (SF T hT phi)-SWi i T hTW phi=Res k (Ds i).
    by rewrite (hDs i hTW) opprB addrC subrK.
  have hX:flatW k (Res k (SF T hT phi)-SWi i T hTW phi) by rewrite hE.
  rewrite -(@current_flat_lipschitz_pushforward_subtract R h2 N P k W V hW hV
    (gs i) (img i) (wl i) _ _ hSW (hu i) hX).
  rewrite (@current_flat_lipschitz_pushforward_congruence R h2 N P k W V hW
    hV (gs i) (img i) (wl i) _ _ hX hD hE).
  have hiE:=hI0 i (leq_trans (leq_addr I1 I0) hi).
  have hDi:=hI1 i (leq_trans (leq_addl I0 I1) hi).
  apply:le_lt_trans (@slice_approximation_push_close i (Ds i) (hDsK i) hD
    (eps/(coef+1)/2) hiE (ltW hc) (ltW hDi)) _.
  rewrite lte_fin;apply:slice_small_product=>//;first exact:ltW.
  exact:slice_half_lt.
exact:(current_flat_sequence_limit_unique hL hR).
Qed.

End SliceImageApproximationLimit.
