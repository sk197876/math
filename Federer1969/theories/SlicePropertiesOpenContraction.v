(** Federer (1969), 4.3.1, p. 435, and 4.3.2 (7), p. 440: the
    contraction T restricted f^# phi commutes with the restriction of
    currents to an open neighbourhood W of spt T (4.1.7, pp. 357-359).
    Supporting file for the approximation argument of 4.3.2 (7),
    p. 440, which replaces U by a neighbourhood of spt T on which the
    smooth approximants of 4.1.14, p. 370, are defined.  The proof
    compares the values on test forms: (T restricted W) restricted psi
    = (T restricted psi~) restricted W for the zero extension psi~ of
    psi, and f# does not see the restriction (4.1.14, p. 371). *)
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

Section SliceOpenContraction.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Local Notation Full:=(fun _:Y=>True).
Local Notation hFull:=(fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Variables U W:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Hypothesis hW:forall x,W x->norm_domain_interior NX W x.
Hypothesis hWU:forall x,W x->U x.
Arguments hU : clear implicits.
Arguments hW : clear implicits.
Arguments hWU : clear implicits.
Variable f:X->Y.
Hypothesis hF:@is_locally_metric_lipschitz R XT YT U f.
Local Notation hFW:=(@metric_local_lipschitz_domain_restriction R XT YT U W
  f hWU hF).
Local Notation A:=(A_m Y R^o n).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation CW d:=(@current_space R h2 N W hW d).
Local Notation DW d:=(@current_test_space R h2 N W hW d).
Local Notation flat d:=(@is_flat_current R h2 N d U hU).
Local Notation flatW d:=(@is_flat_current R h2 N d W hW).
Local Notation incU d:=(smooth_test_inclusion
  (@current_smooth_space_laws R h2 N U hU d)).
Local Notation incW d:=(smooth_test_inclusion
  (@current_smooth_space_laws R h2 N W hW d)).
Local Notation Res d:=(@current_open_restriction R h2 N d W U hW hU hWU).
Local Notation Ext d:=(@current_open_test_extension R h2 N d W U hW hU hWU).
Local Notation spt d:=(@current_support R h2 N U hU d).
Local Notation SU T hT phi:=(@map_slice_form_contraction R h2 N n k U hU
  f hF T hT phi).
Local Notation SW T hT phi:=(@map_slice_form_contraction R h2 N n k W hW
  f hFW T hT phi).

(** Source for [slice_open_contraction_restriction]: (T restricted W)
    restricted psi = (T restricted psi~) restricted W for a test form
    psi of W with zero extension psi~, when spt T is compact and
    contained in W, Federer 4.1.7, pp. 355-359.  Supporting lemma for
    4.3.2 (7), p. 440. *)
Lemma slice_open_contraction_restriction (T:C (k+n)) (psi:DW k):
  @compact XT [set x:XT|spt (k+n) T x]->spt (k+n) T `<=` W->
  @current_contraction R h2 N k n W hW (incW k psi) (Res (k+n) T)=
    Res n (@current_contraction R h2 N k n U hU (incU k (Ext k psi)) T).
Proof.
move=>hCompact hTW.
apply:(@current_values_extensional R h2 N n W hW)=>eta.
rewrite (@current_contraction_evaluation R h2 N k n W hW).
rewrite !(@current_open_restriction_evaluation R h2 N _ W U hW hU hWU).
rewrite (@current_contraction_evaluation R h2 N k n U hU).
set a:=Ext (k+n) _.
set b:=@current_test_form_product R h2 N k n U hU _ _.
rewrite -(@current_compact_smooth_test_value R h2 N (k+n) U hU T hCompact a).
have hWo:@open XT W.
  rewrite openE=>x hx.
  exact:((norm_domain_interior_neighbourhood hNX W x).1 (hW x hx)).
apply:(@current_compact_near_support_smooth_value R h2 N (k+n) U hU T
  hCompact (incU (k+n) a) b W hWo hTW)=>x hx.
have ha:=@current_open_test_extension_values R h2 N (k+n) W U hW hU hWU
  (@current_test_form_product R h2 N k n W hW (incW k psi) eta) x.
have hb:=@current_test_form_product_values R h2 N k n U hU
  (incU k (Ext k psi)) (Ext n eta) x (hWU x hx).
rewrite (@current_test_form_product_values R h2 N k n W hW (incW k psi) eta
  x hx) in ha.
have hpsi:=@current_open_test_extension_values R h2 N k W U hW hU hWU psi x.
have heta:=@current_open_test_extension_values R h2 N n W U hW hU hWU eta x.
apply:(eq_trans ha);rewrite hb;f_equal;[exact:(esym hpsi)|exact:(esym heta)].
Qed.

(** Source for [slice_open_form_contraction]: (T restricted W)
    restricted f^# phi = (T restricted f^# phi) restricted W for T in
    F_m(U) with spt T contained in the open set W, Federer 4.3.1,
    p. 435 (definition of T restricted f^# phi through f#(T restricted
    psi)), with 4.1.7, pp. 357-359, and 4.1.14, p. 371.  Supporting
    lemma for the approximation in 4.3.2 (7), p. 440. *)
Lemma slice_open_form_contraction (T:C (k+n)) (hT:flat (k+n) T)
    (hTW:flatW (k+n) (Res (k+n) T)) (phi:Y->A):
  is_map_slice_bounded_baire_form h2 phi->spt (k+n) T `<=` W->
  SW (Res (k+n) T) hTW phi=Res k (SU T hT phi).
Proof.
move=>hPhi hSW.
have[K hK]:=hT.
have hTK:=@flat_current_supported_support R h2 N (k+n) U hU K T hK.
have hTc:=@current_support_compact_bound R h2 N (k+n) U hU K T hTK.
apply:(@current_values_extensional R h2 N k W hW)=>psi.
rewrite (@map_slice_form_contraction_value R h2 N n k W hW f hFW _ hTW phi
  hPhi psi).
rewrite (@current_open_restriction_evaluation R h2 N k W U hW hU hWU).
rewrite (@map_slice_form_contraction_value R h2 N n k U hU f hF T hT phi
  hPhi).
rewrite /map_slice_functional.
suff->:@map_slice_image R h2 N n k W hW f hFW _ hTW psi=
    @map_slice_image R h2 N n k U hU f hF T hT (Ext k psi) by [].
rewrite /map_slice_image.
set Q:=@current_contraction R h2 N k n U hU (incU k (Ext k psi)) T.
have hEq:=slice_open_contraction_restriction psi hTc hSW.
have[K' hK']:=hTW.
have hQW:flatW n (Res n Q).
  rewrite /Q -hEq;exists K'.
  exact:(@flat_current_smooth_contraction_supported R h2 N k n W hW K'
    (incW k psi) _ hK').
have hQS:spt n Q `<=` W.
  move=>x hx;apply:hSW.
  exact:(@current_contraction_support_subset R h2 N k n U hU
    (incU k (Ext k psi)) T x hx).
rewrite (@current_flat_lipschitz_pushforward_congruence R h2 N n n W Full hW
  hFull f (fun (x:X) (_:W x)=>I) hFW _ (Res n Q) _ hQW hEq).
exact:(esym (@current_flat_lipschitz_pushforward_open_restriction R h2 N n n
  U W Full hU hW hFull hWU f (fun (x:X) (_:U x)=>I) hF Q _ hQS hQW)).
Qed.

End SliceOpenContraction.
