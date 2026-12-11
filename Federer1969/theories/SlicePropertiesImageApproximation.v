(** Federer (1969), 4.3.2 (7), pp. 438 and 440: limits in F_E for the
    approximation step of the first conclusion
    G#[T restricted (H o G)^# (Phi ^ Omega)] =
    (G#T) restricted H^# (Phi ^ Omega).  "The first conclusion of (7)
    is trivial in case G, H, Phi are of class infinity, and may be
    extended to the general case by approximation", 4.3.2, p. 440.
    Here G : U -> V and H : V -> R^n are locally Lipschitzian, G_i
    are smooth approximants of G on an open neighbourhood W of K as
    in 4.1.14, p. 370, and E is a compact subset of V whose interior
    contains G(K).  Proved here (proof details supplied):
    G_i#(T|W) -> G#T in F_E (definition of G# in 4.1.14, p. 371);
    eventually G_i(K) c E, so G_i#Q lies in F_E; and
    (G_i#(T|W)) restricted H^# phi -> (G#T) restricted H^# phi in
    F_E by the continuity of 4.3.1, p. 437.  Phi ^ Omega is replaced
    by any bounded Baire n-form phi on R^n. *)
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
  SlicePropertiesOpenContraction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [slice_small_product]: elementary arithmetic used in the
    epsilon choices of the approximation in Federer 4.3.2, p. 440.
    Supporting lemma: a c < e when 0 <= a, 0 <= c < e/(a+1). *)
Lemma slice_small_product (R:realType) (a c e:R):
  0<=a->0<=c->0<e->c<e/(a+1)->a*c<e.
Proof.
move=>ha hc he hce.
have ha1:0<a+1 by lra.
rewrite ltr_pdivlMr // in hce.
nra.
Qed.

(** Source for [slice_flat_norm_swap]: F_K(-Q) = F_K(Q) for finite
    F_K(Q), the norm property of F_K in 4.1.12, p. 367, used for the
    flat limits of Federer 4.3.2, p. 440.  Supporting lemma. *)
Lemma slice_flat_norm_swap (R:realType) (h2:(1+1:R)!=0) N d
    (U:set (R_n R N)) (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R N)) U x)
    (K:smooth_compact_set
      (inner_norm_real_norm (@euclidean_inner_productP R N)) U)
    (a b:@current_space R h2 N U hU d) (e:R):
  (@current_flat_norm R h2 N d U hU K (a-b)<e%:E)%E->
  (@current_flat_norm R h2 N d U hU K (b-a)<e%:E)%E.
Proof.
move=>hab.
have hfin:(@current_flat_norm R h2 N d U hU K (a-b)< +oo)%E.
  by apply:lt_le_trans hab _;exact:leey.
by rewrite -opprB (current_flat_finite_negate hfin).
Qed.

Section SliceImageApproximation.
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

(** Source for [slice_approximation_push_smooth]: for the smooth
    approximants G_i of 4.1.14, p. 370, the Lipschitz image G_i#Q of
    4.1.14, p. 371, is the smooth image of 4.1.7, p. 359.  Supporting
    lemma for 4.3.2 (7), p. 440. *)
Lemma slice_approximation_push_smooth i d (Q:CW d) (hQK:FlatKW d Q)
    (hQ:flatW d Q):
  PushI i d Q hQ=Smooth i d Q hQK.
Proof.
rewrite (@CurrentFlatLipschitzPushforward.compact_value R h2 N P d W V hW hV
  (gs i) (img i) (wl i) Q hQ KW hQK).
exact:current_compact_lipschitz_pushforward_smooth.
Qed.

Variable E:smooth_compact_set hNZ V.
Hypothesis hInterior:forall x,smooth_compact_carrier K x->
  norm_domain_interior NZ (smooth_compact_carrier E) (G x).
Arguments hInterior : clear implicits.
Local Notation fKi i:=(@current_lipschitz_compact_image R N P W V hW (gs i)
  (img i) (wl i) KW).
Local Notation fK:=(@current_lipschitz_compact_image R N P U V hU G
  hGImage hGLocal K).

(** Source for [slice_approximation_push_limit]: "G#T = lim G_i#T" in
    F_E, the definition of the Lipschitz image in Federer 4.1.14,
    p. 371, applied to T|W.  Supporting lemma for 4.3.2 (7), p. 440. *)
Lemma slice_approximation_push_limit d (T:C d) (hT:flat d T)
    (hTK:FlatK d T) (hTW:flatW d (Res d T)):
  LimitE d E (fun i=>PushI i d (Res d T) hTW) (PushG d T hT).
Proof.
pose hS:=@flat_current_open_restriction R h2 N d U W hU hW hWU K hKW T hTK.
have hQ:=@CurrentCompactLipschitzPushforward.laws R h2 N P d U V hU hV G
  hGImage hGLocal K T hTK.
have hLim:=@current_compact_lipschitz_image_chosen_approximation R h2 N P
  d U V hU hV G hGImage hGLocal K T hTK _ hQ L W gs hApprox E hInterior.
rewrite (@CurrentFlatLipschitzPushforward.compact_value R h2 N P d U V hU
  hV G hGImage hGLocal T hT K hTK).
move=>eps hEps;have[I hI]:=hLim eps hEps;exists I=>i hi.
by rewrite (@slice_approximation_push_smooth i d (Res d T) hS hTW);exact:hI.
Qed.

(** Source for [slice_approximation_eventual_image]: G_i(K) c E for
    large i, by the uniform convergence of 4.1.14, p. 370, since
    G(K) lies in the interior of E.  Supporting lemma for 4.3.2 (7),
    p. 440. *)
Lemma slice_approximation_eventual_image:
  exists I:nat,forall i,(I<=i)%N->forall x,smooth_compact_carrier K x->
    smooth_compact_carrier E (gs i x).
Proof.
have hf:norm_class_zero NX NZ W G:=@norm_open_local_lipschitz_class_zero
  R X Z NX NZ hNX hNZ W G hW
  (@metric_local_lipschitz_domain_restriction R XT ZT U W G hWU hGLocal).
have[I hI]:=@current_smooth_approximation_eventual_compact_image R N P W V
  KW G gs hGs (fun x hx=>hGImage x (hWU hx)) hf E hInterior.
by exists I=>i hi x hx;exact:hI i hi x hx.
Qed.

(** Source for [slice_approximation_push_flat]: G_i#Q lies in F_E when
    G_i(K) c E, since spt G_i#Q c G_i(K), Federer 4.1.14, p. 371.
    Supporting lemma for 4.3.2 (7), p. 440. *)
Lemma slice_approximation_push_flat i d (Q:CW d) (hQK:FlatKW d Q)
    (hQ:flatW d Q):
  (forall x,smooth_compact_carrier K x->smooth_compact_carrier E (gs i x))->
  FlatE d E (PushI i d Q hQ).
Proof.
move=>hiE.
rewrite (@CurrentFlatLipschitzPushforward.compact_value R h2 N P d W V hW hV
  (gs i) (img i) (wl i) Q hQ KW hQK).
apply:(@flat_current_compact_monotone R h2 P d V hV (fKi i) E _ _
  (@CurrentCompactLipschitzPushforward.laws R h2 N P d W V hW hV (gs i)
    (img i) (wl i) KW Q hQK).1).
rewrite current_lipschitz_compact_image_carrier=>y [x hx <-].
exact:hiE.
Qed.

(** Source for [slice_approximation_image_flat]: G#T lies in F_E,
    since spt G#T c G(K) c E, Federer 4.1.14, p. 371.  Supporting
    lemma for 4.3.2 (7), p. 440. *)
Lemma slice_approximation_image_flat d (T:C d) (hT:flat d T)
    (hTK:FlatK d T):
  FlatE d E (PushG d T hT).
Proof.
rewrite (@CurrentFlatLipschitzPushforward.compact_value R h2 N P d U V hU
  hV G hGImage hGLocal T hT K hTK).
apply:(@flat_current_compact_monotone R h2 P d V hV fK E _ _
  (@CurrentCompactLipschitzPushforward.laws R h2 N P d U V hU hV G
    hGImage hGLocal K T hTK).1).
rewrite current_lipschitz_compact_image_carrier=>y [x hx <-].
exact:(@norm_domain_interior_member R Z NZ hNZ _ _ (hInterior x hx)).
Qed.

(** Source for [slice_approximation_contraction_limit]:
    (G_i#(T|W)) restricted H^# phi -> (G#T) restricted H^# phi in
    F_E, by the flat continuity of T restricted H^# phi in T,
    Federer 4.3.1, p. 437 (estimate of p. 436).  Supporting lemma
    for 4.3.2 (7), p. 440. *)
Lemma slice_approximation_contraction_limit (T:C (k+n))
    (hT:flat (k+n) T) (hTK:FlatK (k+n) T) (hTW:flatW (k+n) (Res (k+n) T))
    (hGT:flatV (k+n) (PushG (k+n) T hT))
    (hQ:forall i,flatV (k+n) (PushI i (k+n) (Res (k+n) T) hTW))
    (phi:Y->A):
  is_map_slice_bounded_baire_form h2 phi->
  LimitE k E (fun i=>SH (PushI i (k+n) (Res (k+n) T) hTW) (hQ i) phi)
    (SH (PushG (k+n) T hT) hGT phi).
Proof.
move=>hPhi.
have[I hI]:=slice_approximation_eventual_image.
have hSW:=@flat_current_open_restriction R h2 N (k+n) U W hU hW hWU K hKW
  T hTK.
pose u j:=PushI (j+I) (k+n) (Res (k+n) T) hTW.
have huK:forall j,FlatE (k+n) E (u j).
  move=>j;apply:(@slice_approximation_push_flat (j+I) (k+n) _ hSW hTW).
  exact:hI (leq_addl j I).
have hLim:=slice_approximation_push_limit hT hTK hTW.
have hConv:forall eps:R,0<eps->exists J:nat,forall j,(J<=j)%N->
    (FE (k+n) E (u j-PushG (k+n) T hT)<eps%:E)%E.
  move=>eps hEps;have[J hJ]:=hLim eps hEps;exists J=>j hj.
  apply:slice_flat_norm_swap;apply:hJ.
  exact:(leq_trans hj (leq_addr I j)).
have hCont:=@federer_4_3_1_flat_continuity R h2 P n k V hV H hHLocal E u
  (PushG (k+n) T hT) huK (slice_approximation_image_flat hT hTK)
  (fun j=>hQ (j+I)) hGT phi hPhi hConv.
move=>eps hEps;have[J hJ]:=hCont eps hEps;exists (J+I)=>i hi.
have hIi:(I<=i)%N:=leq_trans (leq_addl J I) hi.
rewrite -(subnK hIi);apply:slice_flat_norm_swap;apply:hJ.
by rewrite -(leq_add2r I) subnK.
Qed.

End SliceImageApproximation.
