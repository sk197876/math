(** Federer (1969), 4.3.2 (7), p. 438: the first conclusion
    G#[T restricted (H o G)^# (Phi ^ Omega)] =
    (G#T) restricted H^# (Phi ^ Omega) whenever G : U -> V and
    H : V -> R^n are locally Lipschitzian, V open in a Euclidean space,
    under the conditions of 4.3.1 (T flat with compact support).
    Proof (p. 440): "trivial in case G, H, Phi are of class infinity,
    and may be extended to the general case by approximation"; the
    case n > 0 is SlicePropertiesImageContractionPositive.  Proof
    detail supplied for n = 0: R^0 has one point, so H o G_i = H o G
    and (T|W) restricted (H o G_i)^# phi = (T restricted
    (H o G)^# phi)|W exactly; the approximation step then needs no
    limit of contractions.  Divergence: Phi ^ Omega is replaced by
    any bounded Baire n-form phi on R^n (Phi ^ Omega is such a form
    for bounded Baire Phi), and the flatness of the currents to which
    G# and the contractions are applied is passed as hypotheses, as in
    the library interfaces. *)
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
  SlicePropertiesOpenContraction SlicePropertiesLipschitzLimit
  SlicePropertiesImageApproximation SlicePropertiesImageApproximationLimit
  CurrentNestedSmoothApproximation KirszbraunExtensionUP
  KirszbraunExtensionSealed SlicePropertiesImageContractionPositive.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [slice_rn0_eq]: R^0 = {0}, Federer 1.0, used for the
    case n = 0 of 4.3.2 (7), p. 438.  Supporting lemma. *)
Lemma slice_rn0_eq (R:realType) (y z:R_n R 0):y=z.
Proof. by apply/ffunP=>-[]. Qed.

Section SliceImageContraction.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N P k:nat.
Local Notation X:=(R_n R N).
Local Notation Z:=(R_n R P).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NZ:=(inner_norm (@euclidean_inner_productP R P)).
Local Notation NY n:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNZ:=(inner_norm_real_norm (@euclidean_inner_productP R P)).
Local Notation hNY n:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation ZT:=(real_norm_metric_space hNZ).
Local Notation YT n:=(real_norm_metric_space (hNY n)).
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
Local Notation A n:=(A_m (R_n R n) R^o n).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation flat d:=(@is_flat_current R h2 N d U hU).
Local Notation flatV d:=(@is_flat_current R h2 P d V hV).
Local Notation PushG d T hT:=(@CurrentFlatLipschitzPushforward.value
  R h2 N P d U V hU hV G hGImage hGLocal T hT).
Local Notation fl n H hH:=(@metric_local_lipschitz_composition R XT ZT
  (YT n) U V G H hGImage hGLocal hH).
Local Notation SF n H hH T hT phi:=(@map_slice_form_contraction R h2 N n k
  U hU (fun x:X=>H (G x)) (fl n H hH) T hT phi).
Local Notation SH n H hH Q hQ phi:=(@map_slice_form_contraction R h2 P n k
  V hV H hH Q hQ phi).

(** Source for [slice_contraction_map_congr]: T restricted f^# phi
    depends only on the map f, Federer 4.3.1, p. 436 (the local
    Lipschitz witness is irrelevant).  Supporting lemma for 4.3.2 (7),
    p. 438. *)
Lemma slice_contraction_map_congr n {W:set X}
    {hW:forall x,W x->norm_domain_interior NX W x} {f1 f2:X->R_n R n}
    {h1:@is_locally_metric_lipschitz R XT (YT n) W f1}
    {h2':@is_locally_metric_lipschitz R XT (YT n) W f2}
    {T:@current_space R h2 N W hW (k+n)} {hT:@is_flat_current R h2 N (k+n) W
      hW T} {phi:R_n R n->A n}:
  f1=f2->@map_slice_form_contraction R h2 N n k W hW f1 h1 T hT phi=
    @map_slice_form_contraction R h2 N n k W hW f2 h2' T hT phi.
Proof. by move=>e;subst f2;rewrite (Prop_irrelevance h1 h2'). Qed.

(** Source for [slice_image_contraction_zero]: the first conclusion of
    Federer 4.3.2 (7), p. 438, in the case n = 0, by the approximation
    of p. 440 (here without a limit of contractions).  Supporting
    theorem (case n = 0 of the endpoint). *)
Theorem slice_image_contraction_zero (H:Z->R_n R 0)
    (hH:@is_locally_metric_lipschitz R ZT (YT 0) V H) (T:C (k+0))
    (hT:flat (k+0) T) (phi:R_n R 0->A 0) (hS:flat k (SF 0 H hH T hT phi))
    (hGT:flatV (k+0) (PushG (k+0) T hT)):
  is_map_slice_bounded_baire_form h2 phi->
  PushG k (SF 0 H hH T hT phi) hS=SH 0 H hH (PushG (k+0) T hT) hGT phi.
Proof.
move=>hPhi.
have[K hTK]:=hT.
have[E [Lf [Lg [Zf [Zg [a [b [hInt [hB hA]]]]]]]]]:=
  @current_nested_compact_smooth_approximations_exists R N P 0 U V
    (fun _=>True) hU hV (fun y _=>norm_full_domain_interior (NY 0) y) G H
    hGImage (fun _ _=>I) hGLocal hH K.
have hZgV:forall y,Zg y->V y.
  move=>y hy;apply:(current_compact_smooth_closure_in_domain hB).
  exact:subset_closure.
have hA':@is_current_compact_smooth_approximation R N P U V K G Lf Zf a.
  case:hA=>h1 h2' h3 h4 h5 h6 h7 h8 h9 h10 h11;split=>//.
  by move=>i x hx;apply:hZgV;exact:h7.
pose hZf:=current_compact_smooth_domain_open hA'.
pose hZfU:=current_compact_smooth_domain_in_domain hA'.
pose hKZf:=current_compact_smooth_domain_contains hA'.
have hSK:=@federer_4_3_1_flat R h2 N 0 U hU _ (fl 0 H hH) k K T hT phi hPhi
  hTK.
have hSpt:@current_support R h2 N U hU (k+0) T `<=` Zf.
  move=>x hx;apply:(hKZf).
  exact:(flat_current_supported_support hTK hx).
apply:(slice_approximation_image_contraction (hApprox:=hA') hInt hTK hS hGT
  (Ds:=fun _=>0) hPhi).
- move=>i;have:=@subspace_sub R (C k) (@flat_current_subspace R h2 N k U hU
    K) _ _ hSK hSK.
  by rewrite subrr.
- move=>i hTW.
  have h0:=linB (hom_linear (@current_open_restriction R h2 N k Zf U hZf hU
    hZfU)) 0 0.
  rewrite !subrr in h0;rewrite h0 subr0.
  rewrite -(@slice_open_form_contraction R h2 N 0 k U Zf hU hZf hZfU _
    (fl 0 H hH) T hT hTW phi hPhi hSpt).
  by apply:slice_contraction_map_congr;apply:funext=>x;exact:slice_rn0_eq.
by move=>eps hEps;exists 0%N=>i _;rewrite current_flat_norm_zero lte_fin.
Qed.

(** Source for [federer_4_3_2_7_contraction]: "(7) If G: U -> V and
    H: V -> R^n are locally Lipschitzian, where V is an open subset of
    some Euclidean space, then G#[T restricted (H o G)^# (Phi ^ Omega)]
    = (G#T) restricted H^# (Phi ^ Omega)", Federer 4.3.2 (7), p. 438,
    first conclusion; proof on p. 440.  Direct formalisation, with
    Phi ^ Omega generalised to any bounded Baire n-form phi. *)
Theorem federer_4_3_2_7_contraction n (H:Z->R_n R n)
    (hH:@is_locally_metric_lipschitz R ZT (YT n) V H) (T:C (k+n))
    (hT:flat (k+n) T) (phi:R_n R n->A n) (hS:flat k (SF n H hH T hT phi))
    (hGT:flatV (k+n) (PushG (k+n) T hT)):
  is_map_slice_bounded_baire_form h2 phi->
  PushG k (SF n H hH T hT phi) hS=SH n H hH (PushG (k+n) T hT) hGT phi.
Proof.
case:n H hH T hT phi hS hGT=>[|j] H hH T hT phi hS hGT.
  exact:slice_image_contraction_zero.
exact:(@slice_image_contraction_positive R h2 N P j k U hU V hV G H hGImage
  hGLocal hH T hT phi hS hGT).
Qed.

End SliceImageContraction.
