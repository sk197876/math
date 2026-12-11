(** Federer (1969), 4.3.1, pp. 436-437, as used in 4.3.2 (7), p. 440:
    continuity of T restricted g^# phi in the map g for a sequence of
    Lipschitzian maps g_i with a common Lipschitz constant converging
    uniformly on K.  Federer states the limit at the top of p. 437 for
    maps of class infinity; the estimates of p. 436 he derives it from
    ("F_K(T restricted g^# phi - T restricted f^# phi) <= 2^m M(phi)
    [||T|| + ||boundary T||](|g - f| sigma^(n-1))" for normal T, and
    "F_K(T restricted f^# phi) <= Lip(f|K)^n F_K(T) M(phi)") hold for
    every pair of locally Lipschitzian maps, with sigma as in 4.1.14.
    This file repeats that deduction for globally Lipschitzian maps,
    with the constant sigma = c + c_f of Rademacher's theorem.  It is a
    supporting file for the approximation in 4.3.2 (7), p. 440, where
    H o G_i is not of class infinity. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring.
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
  CurrentCompactSmoothAgreement FlatCurrentSmoothContraction MapSliceSupport
  LipschitzUP LipschitzConstant OpenLocalLipschitzCompact MapSliceSmoothLimit
  MapSliceHomotopyFlat MapSliceContinuity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceLipschitzLimit.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N j k:nat.
Local Notation n:=j.+1.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU : clear implicits.

(** Source for [slice_norm_lipschitz_local]: a map with Lip(g) <= b
    is locally Lipschitzian, Federer 2.2.7, p. 64.  Supporting lemma
    for 4.3.2 (7), p. 440. *)
Lemma slice_norm_lipschitz_local (g:X->Y) (b:R):
  0<=b->(forall x y,NY (g x-g y)<=b*NX (x-y))->
  @is_locally_metric_lipschitz R XT YT U g.
Proof.
move=>hb hg x _;exists setT;split;first exact:filterT.
exists (b+1);split;first lra.
split;first lra.
move=>u v _ _.
apply:le_trans (hg u v) _.
apply:ler_wpM2r;last lra.
exact:(real_seminorm_nonnegative hNX.1).
Qed.

(** Source for [slice_norm_lipschitz_least]: Lip(g|K) exists and
    Lip(g|K) <= b when Lip(g) <= b, Federer 2.2.7, p. 64.  Supporting
    lemma for 4.3.2 (7), p. 440. *)
Lemma slice_norm_lipschitz_least (K:smooth_compact_set hNX U) (g:X->Y)
    (b:R):
  0<=b->(forall x y,NY (g x-g y)<=b*NX (x-y))->
  exists L:R,@is_least_metric_lipschitz_constant R XT YT
    (smooth_compact_carrier K) g L /\ L<=b.
Proof.
move=>hb hg.
have hK:=@norm_open_local_lipschitz_compact R X Y NX NY hNX hNY U g
  (smooth_compact_carrier K) hU (slice_norm_lipschitz_local hb hg)
  (smooth_compact_is_compact K) (smooth_compact_in_domain K).
have hL:=metric_lipschitz_constant_specification hK.
exists (metric_lipschitz_constant hK);split;first exact:hL.
apply:(least_metric_lipschitz_minimal hL).
split=>// u v _ _;exact:hg u v.
Qed.

Variables (f:X->Y) (gs:nat->X->Y) (cf c:R).
Hypothesis hcf:0<=cf.
Hypothesis hc:0<=c.
Hypothesis hf:forall x y,NY (f x-f y)<=cf*NX (x-y).
Hypothesis hgs:forall i x y,NY (gs i x-gs i y)<=c*NX (x-y).
Local Notation hfL:=(slice_norm_lipschitz_local hcf hf).
Local Notation hgL i:=(slice_norm_lipschitz_local hc (hgs i)).
Local Notation A:=(A_m Y R^o n).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation M d:=(@CurrentMass.value R h2 N d U hU).
Local Notation bd d:=(@current_boundary R h2 N d U hU).
Local Notation Tr a b e:=(@current_degree_transport R h2 N U hU a b e).
Local Notation flat d:=(@is_flat_current R h2 N d U hU).
Local Notation FlatK d K:=(@is_flat_current_supported_in R h2 N d U hU K).
Local Notation FK d K:=(@current_flat_norm R h2 N d U hU K).
Local Notation S g hg T hT phi:=
  (@map_slice_form_contraction R h2 N n k U hU g hg T hT phi).

(** Source for [slice_lipschitz_limit]: "F_K(T restricted f_j^# phi -
    T restricted f^# phi) -> 0 as j -> infinity", Federer 4.3.1,
    p. 437, here for maps g_i with Lip(g_i) <= c (instead of class
    infinity with bounded derivatives on K) converging uniformly on K
    to f with Lip(f) <= c_f, deduced from the estimates of p. 436 as
    Federer does.  Supporting lemma for 4.3.2 (7), p. 440. *)
Theorem slice_lipschitz_limit (K:smooth_compact_set hNX U) (T:C (k+n))
    (hTK:FlatK (k+n) K T) (hT:flat (k+n) T) (phi:Y->A):
  is_map_slice_bounded_baire_form h2 phi->
  (forall e:R,0<e->exists I:nat,forall i,(I<=i)%N->
    forall x,smooth_compact_carrier K x->NY (gs i x-f x)<=e)->
  forall eps:R,0<eps->exists I:nat,forall i,(I<=i)%N->
    (FK k K (S (gs i) (hgL i) T hT phi-S f hfL T hT phi)<eps%:E)%E.
Proof.
move=>hPhi hConv eps hEps.
have[B [hB0 hB]]:=hPhi.2.
have[L [hLeast _]]:=slice_norm_lipschitz_least K hcf hf.
have hL0:0<=L:=(least_metric_lipschitz_bound hLeast).1.
pose sigma:=fun _:X=>(c+cf:R^o).
have hSigma:norm_class_zero NX (fun t:R^o=>`|t|) U sigma.
  exact:(norm_class_zero_constant (@scalar_absolute_value_norm R) _ hU).
have hFMaj:@is_current_ae_differential_majorant R N n U f sigma.
  apply:(map_slice_lipschitz_ae_majorant hU hcf hf)=>x _.
  by rewrite /sigma lerDr.
have hGMaj i:@is_current_ae_differential_majorant R N n U (gs i) sigma.
  apply:(map_slice_lipschitz_ae_majorant hU hc (hgs i))=>x _.
  by rewrite /sigma lerDl.
pose c0:=c+cf.
have hSigmaK x:smooth_compact_carrier K x->sigma x<=c0 by [].
pose a1:=c^+n*B.
pose a2:=L^+n*B.
have ha1:0<=a1 by rewrite /a1;apply:mulr_ge0=>//;exact:exprn_ge0.
have ha2:0<=a2 by rewrite /a2;apply:mulr_ge0=>//;exact:exprn_ge0.
pose delta:=eps/(2*(a1+a2+1)).
have hDelta:0<delta by rewrite /delta;apply:divr_gt0=>//;
  apply:mulr_gt0;lra.
have[P [hPN hPF]]:=hTK delta hDelta.
have hPK:FlatK (k+n) K P:=map_slice_normal_flat hPN.
have hPflat:flat (k+n) P:=ex_intro _ K hPK.
have hDK:FlatK (k+n) K (T-P).
  exact:(@subspace_sub R (C (k+n)) (@flat_current_subspace R h2 N (k+n) U hU
    K) T P hTK hPK).
have[d [hd0 hd]]:=map_slice_flat_norm_value hDK.
have hdD:d<delta by rewrite -lte_fin -hd.
have hTrN:=(@normal_current_degree_transport R h2 N U hU _ _ (addnS k j)
  P).1 hPN.1.
have hNM:=normal_current_finite_normal_mass hTrN.
have hM0:=@current_mass_nonnegative R h2 N (k+j).+1 U hU
  (Tr _ _ (addnS k j) P).
have hdM0:=@current_mass_nonnegative R h2 N (k+j) U hU
  (bd (k+j) (Tr _ _ (addnS k j) P)).
have hPfin:(M (k+n) P< +oo)%E.
  rewrite -(@current_mass_degree_transport R h2 N U hU _ _ (addnS k j) P).
  by apply:le_lt_trans hNM;exact:leeDl hdM0.
have hdPfin:(M (k+j) (bd (k+j) (Tr _ _ (addnS k j) P))< +oo)%E.
  by apply:le_lt_trans hNM;exact:leeDr hM0.
have[mP [hmP0 hmP]]:=@current_finite_mass_value R h2 N (k+n) U hU _ hPfin.
have[mdP [hmdP0 hmdP]]:=@current_finite_mass_value R h2 N (k+j) U hU _
  hdPfin.
pose kh:=2^+(k+n)*B*(c0^+j*(mP+mdP)).
have hc0:0<=c0 by rewrite /c0;apply:addr_ge0.
have hkh:0<=kh.
  rewrite /kh;apply:mulr_ge0;first by apply:mulr_ge0=>//;exact:exprn_ge0.
  by apply:mulr_ge0;[exact:exprn_ge0|exact:addr_ge0].
pose e:=eps/(2*(kh+1)).
have he:0<e by rewrite /e;apply:divr_gt0=>//;apply:mulr_gt0;lra.
have[I hI]:=hConv e he.
exists I=>i hi.
have[Li [hLi hLic]]:=slice_norm_lipschitz_least K hc (hgs i).
have hLi0:0<=Li:=(least_metric_lipschitz_bound hLi).1.
have h1:=map_slice_form_contraction_flat_difference (hgL i) hLi hTK hPK hT
  hPflat hPhi hB hd.
have h1':(Li^+n*d*B<=a1*d)%R.
  rewrite /a1 mulrAC;apply:ler_wpM2r=>//;apply:ler_wpM2r=>//.
  by apply:lerXn2r;rewrite ?nnegrE.
have he' x:smooth_compact_carrier K x->NY (gs i x-f x)<=e.
  by move=>hx;exact:hI i hi x hx.
have h2':=map_slice_homotopy_flat_sup_bound hfL (hgL i) hSigma hFMaj
  (hGMaj i) hPflat hPN hPhi hB he' hSigmaK hmP hmdP.
have hPT:FK (k+n) K (P-T)=d%:E.
  rewrite -opprB current_flat_finite_negate// hd;exact:ltry.
have h3:=map_slice_form_contraction_flat_difference hfL hLeast hPK hTK
  hPflat hT hPhi hB hPT.
have hSplit:S (gs i) (hgL i) T hT phi-S f hfL T hT phi=
    (S (gs i) (hgL i) T hT phi-S (gs i) (hgL i) P hPflat phi)+
    ((S (gs i) (hgL i) P hPflat phi-S f hfL P hPflat phi)+
     (S f hfL P hPflat phi-S f hfL T hT phi)).
  by rewrite !subrKA.
rewrite hSplit.
apply:le_lt_trans (current_flat_norm_triangle _ _ _) _.
apply:le_lt_trans (leeD (lexx _) (current_flat_norm_triangle _ _ _)) _.
apply:le_lt_trans (leeD h1 (leeD h2' h3)) _.
rewrite -!EFinD lte_fin.
apply:le_lt_trans (lerD h1' (lexx _)) _.
have->:2^+(k+n)*B*(e*c0^+j*(mP+mdP))=e*kh by rewrite /kh;ring.
have->:L^+n*d*B=a2*d by rewrite /a2;ring.
exact:(map_slice_limit_arithmetic ha1 ha2 hkh hd0 hEps hdD (erefl e)).
Qed.

End SliceLipschitzLimit.
