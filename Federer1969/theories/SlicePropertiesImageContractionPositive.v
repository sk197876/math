(** Federer (1969), 4.3.2 (7), pp. 438 and 440: the first conclusion
    G#[T restricted (H o G)^# (Phi ^ Omega)] =
    (G#T) restricted H^# (Phi ^ Omega) for locally Lipschitzian
    G : U -> V and H : V -> R^n, in the case n > 0.  "The first
    conclusion of (7) is trivial in case G, H, Phi are of class
    infinity, and may be extended to the general case by
    approximation", 4.3.2, p. 440.  Proof details supplied: G_i are
    smooth approximants of G on an open W containing K, with values in
    an open Z' whose closure is a compact subset of V (4.1.14, p. 370,
    nested as in the composition proof of 4.1.14, p. 371); H is
    Lipschitzian on Clos Z' and H o G on Clos W (2.2.7, p. 64); g_i and
    g are Kirszbraun extensions (2.10.43, p. 201) of H o G_i and H o G
    restricted to W, with common Lipschitz constants; g_i -> g
    uniformly on K; the limit of 4.3.1, p. 437, gives
    F_K(T restricted g_i^# phi - T restricted g^# phi) -> 0; the
    contractions depend only on the map near spt T (4.3.1, p. 436).
    Phi ^ Omega is replaced by any bounded Baire n-form phi on R^n. *)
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
  KirszbraunExtensionSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceImageContractionPositive.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N P j k:nat.
Local Notation n:=j.+1.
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
Local Notation IX:=(inner_metric_space (@euclidean_inner_productP R N)).
Local Notation IY:=(inner_metric_space (@euclidean_inner_productP R n)).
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
Local Notation A:=(A_m Y R^o n).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation flat d:=(@is_flat_current R h2 N d U hU).
Local Notation flatV d:=(@is_flat_current R h2 P d V hV).
Local Notation FlatK d K:=(@is_flat_current_supported_in R h2 N d U hU K).
Local Notation FK d K:=(@current_flat_norm R h2 N d U hU K).
Local Notation PushG d T hT:=(@CurrentFlatLipschitzPushforward.value
  R h2 N P d U V hU hV G hGImage hGLocal T hT).
Local Notation S g hg T hT phi:=(@map_slice_form_contraction R h2 N n k U hU
  g hg T hT phi).
Local Notation SH T hT phi:=(@map_slice_form_contraction R h2 P n k V hV
  H hHLocal T hT phi).

(** Source for [slice_kirszbraun_global]: Kirszbraun's extension of a
    map Lipschitzian on a subset of R^N to R^n with the same constant,
    Federer 2.10.43, p. 201, in the norms of R^N and R^n.  Supporting
    lemma for 4.3.2 (7), p. 440. *)
Lemma slice_kirszbraun_global (Sx:set X) (g:X->Y) (c:R):
  0<=c->(forall x y,Sx x->Sx y->NY (g x-g y)<=c*NX (x-y))->
  exists g':X->Y,(forall x,Sx x->g' x=g x) /\
    forall x y,NY (g' x-g' y)<=c*NX (x-y).
Proof.
move=>hc hb.
have hg:@is_metric_lipschitz_bound R IX IY Sx g c.
  by split=>// x y hx hy;rewrite !inner_metric_distanceE;exact:hb.
have hL:=@KirszbraunExtension.laws R N n Sx g c hg.
exists (@KirszbraunExtension.value R N n Sx g c hg);split.
  exact:(kirszbraun_extension_agreement_law hL).
move=>x y;have:=(kirszbraun_extension_bound_law hL).2 x y I I.
by rewrite !inner_metric_distanceE.
Qed.

(** Source for [slice_image_contraction_positive]: the first conclusion
    of Federer 4.3.2 (7), p. 438, "trivial in case G, H, Phi are of
    class infinity, and may be extended to the general case by
    approximation", p. 440, for n > 0 and any bounded Baire n-form
    phi.  Supporting theorem (case n > 0 of the endpoint). *)
Theorem slice_image_contraction_positive (T:C (k+n)) (hT:flat (k+n) T)
    (phi:Y->A) (hS:flat k (S f hFLocal T hT phi))
    (hGT:flatV (k+n) (PushG (k+n) T hT)):
  is_map_slice_bounded_baire_form h2 phi->
  PushG k (S f hFLocal T hT phi) hS=SH (PushG (k+n) T hT) hGT phi.
Proof.
move=>hPhi.
have[K hTK]:=hT.
have[E [Lf [Lg [Zf [Zg [a [b [hInt [hB hA]]]]]]]]]:=
  @current_nested_compact_smooth_approximations_exists R N P n U V
    (fun _=>True) hU hV (fun y _=>norm_full_domain_interior NY y) G H
    hGImage (fun _ _=>I) hGLocal hHLocal K.
have hZgV:forall y,Zg y->V y.
  move=>y hy;apply:(current_compact_smooth_closure_in_domain hB).
  exact:subset_closure.
have hA':@is_current_compact_smooth_approximation R N P U V K G Lf Zf a.
  case:hA=>h1 h2' h3 h4 h5 h6 h7 h8 h9 h10 h11;split=>//.
  by move=>i x hx;apply:hZgV;exact:h7.
pose hZf:=current_compact_smooth_domain_open hA'.
pose hZfU:=current_compact_smooth_domain_in_domain hA'.
pose hKZf:=current_compact_smooth_domain_contains hA'.
have[cH [_ [hcH0 hcH]]]:=@norm_open_local_lipschitz_compact R Z Y NZ NY hNZ
  hNY V H _ hV hHLocal (current_compact_smooth_closure_compact hB)
  (current_compact_smooth_closure_in_domain hB).
have hHL:forall y z,@closure ZT Zg y->@closure ZT Zg z->
    NY (H y-H z)<=cH*NZ (y-z).
  by move=>y z hy hz;have:=hcH y z hy hz;rewrite !real_norm_metric_distanceE.
have[cF [_ [hcF0 hcF]]]:=@norm_open_local_lipschitz_compact R X Y NX NY hNX
  hNY U f _ hU hFLocal (current_compact_smooth_closure_compact hA)
  (current_compact_smooth_closure_in_domain hA).
have hLf0:=current_compact_smooth_bound_nonnegative hA.
have hc0:0<=cH*Lf by apply:mulr_ge0.
have hgiE:forall i,exists g':X->Y,(forall x,Zf x->g' x=H (a i x)) /\
    forall x y,NY (g' x-g' y)<=(cH*Lf)*NX (x-y).
  move=>i;apply:slice_kirszbraun_global=>// x y hx hy.
  have[_ hLa]:=current_compact_smooth_lipschitz hA i.
  have:=hLa x y hx hy;rewrite !real_norm_metric_distanceE=>hxy.
  apply:le_trans (hHL _ _ (subset_closure (current_compact_smooth_image hA i
    hx)) (subset_closure (current_compact_smooth_image hA i hy))) _.
  by rewrite -mulrA;apply:ler_wpM2l.
have hfb:forall x y,Zf x->Zf y->NY (f x-f y)<=cF*NX (x-y).
  move=>x y hx hy;have:=hcF x y (subset_closure hx) (subset_closure hy).
  by rewrite !real_norm_metric_distanceE.
have[g [hgW hg]]:=slice_kirszbraun_global hcF0 hfb.
have[gi hgi]:=choice hgiE.
have hgiW:=fun i=>(hgi i).1.
have hgis:=fun i=>(hgi i).2.
pose hgL:=@slice_norm_lipschitz_local R N j U g cF hcF0 hg.
pose hgiL i:=@slice_norm_lipschitz_local R N j U (gi i) (cH*Lf) hc0 (hgis i).
have hConv:forall e:R,0<e->exists I:nat,forall i,(I<=i)%N->
    forall x,smooth_compact_carrier K x->NY (gi i x-g x)<=e.
  move=>e he.
  have h1:0<cH+1 by lra.
  have hq:0<e/(cH+1) by apply:divr_gt0.
  have[I hI]:=current_compact_smooth_uniform hA' hq.
  exists I=>i hi x hx.
  have hxZ:Zf x:=hKZf x hx.
  rewrite (hgiW i x hxZ) (hgW x hxZ).
  have hGx:@closure ZT Zg (G x).
    apply:subset_closure;apply:(current_compact_smooth_domain_contains hB).
    exact:(@norm_domain_interior_member R Z NZ hNZ (smooth_compact_carrier E)
      (G x) (hInt x hx)).
  apply:ltW;apply:le_lt_trans (hHL _ _ (subset_closure
    (current_compact_smooth_image hA i hxZ)) hGx) _.
  apply:slice_small_product=>//;first exact:(real_seminorm_nonnegative hNZ.1).
  exact:hI i hi x hx.
have hLim:=fun eps (hEps:0<eps)=>slice_lipschitz_limit hcF0 hc0 hg hgis hTK
  hT hPhi hConv hEps.
have hSpt:@current_support R h2 N U hU (k+n) T `<=` Zf.
  move=>x hx;apply:(hKZf).
  exact:(flat_current_supported_support hTK hx).
have hfg:forall x,Zf x->f x=g x by move=>x hx;rewrite hgW.
apply:(slice_approximation_image_contraction (hApprox:=hA') hInt hTK hS hGT
  (Ds:=fun i=>S g hgL T hT phi-S (gi i) (hgiL i) T hT phi) hPhi).
- move=>i;apply:(@subspace_sub R (C k) (@flat_current_subspace R h2 N k U hU
    K)).
    exact:(@federer_4_3_1_flat R h2 N n U hU g hgL k K T hT phi hPhi hTK).
  exact:(@federer_4_3_1_flat R h2 N n U hU (gi i) (hgiL i) k K T hT phi hPhi
    hTK).
- move=>i hTW.
  rewrite (linB (hom_linear _)) (@map_slice_form_contraction_locality R h2 N j
    k U hU Zf hZf hZfU f g hFLocal hgL hfg T hT hSpt phi hPhi).
  rewrite opprB addrC subrK.
  rewrite -(@slice_open_form_contraction R h2 N n k U Zf hU hZf hZfU (gi i)
    (hgiL i) T hT hTW phi hPhi hSpt).
  pose hTWK:=@flat_current_open_restriction R h2 N (k+n) U Zf hU hZf hZfU K
    hKZf T hTK.
  pose RT:=@current_open_restriction R h2 N (k+n) Zf U hZf hU hZfU T.
  have hSptW:@current_support R h2 N Zf hZf (k+n) RT `<=` Zf.
    move=>x hx;apply:(hKZf).
    exact:(flat_current_supported_support hTWK hx).
  apply:(@map_slice_form_contraction_locality R h2 N j k Zf hZf Zf hZf
    (fun x hx=>hx) _ _ _ _ _ RT hTW hSptW phi hPhi).
  by move=>x hx;rewrite hgiW.
move=>eps hEps;have[I hI]:=hLim eps hEps;exists I=>i hi.
by apply:slice_flat_norm_swap;exact:hI i hi.
Qed.
End SliceImageContractionPositive.
