(** Federer (1969), 4.2.27, p. 432, supporting lemmas for the
    supplement to 4.1.31(2): "Combining this proposition with 4.1.28 we
    can now supplement 4.1.31(2) by the statement that r is an integer
    in case Gamma in F_m^loc(U)."  Here U is an open subset of R^n, while
    the proposition of 4.2.27 and the closure theorem 4.2.16 are stated
    for R^n.  Federer passes between currents in U with compact support
    and currents in R^n without comment.  This file supplies the passage:
    the image i_# T of a flat current T in an open set U under the
    inclusion i of U into an open set V (4.1.14, p. 371) restricts back
    to T (4.1.7, p. 356, 4.1.10, p. 364), and preserves rectifiability
    (4.1.24, p. 380).  With V = R^n it gives the consequence of
    4.2.16(2), p. 413, for normal rectifiable currents in U:
    [flat_chain_localisation_open_boundary_rectifiable]. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormRegularityOperations NormClassOneUP
  NormClassOneLocalLipschitz NormLocalLipschitzScalarProduct LipschitzUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LinearBasis FiniteCoordinates CurrentSpaces
  CurrentBoundary CurrentBoundarySupport CurrentSupportGeometry
  SmoothCompactSet SmoothCompactSetExtensionality SmoothCompactNeighbourhoods
  CurrentOpenIdentitySmooth CurrentLipschitzCompactImage
  CurrentCompactLipschitzPushforwardSealed
  CurrentCompactLipschitzPushforwardSmooth
  CurrentCompactPushforwardAlgebra CurrentCompactMapProper CurrentProperSupport
  CurrentCompactInclusionRestriction CurrentOpenRestriction
  CurrentOpenRestrictionBoundary CurrentOpenRestrictionSupport
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzPushforwardBoundary
  CurrentFlatNorm FlatCurrentsUP FlatCurrentFinite CurrentMassSealed
  NormalCurrentsUP NormalCurrentBoundary
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  RectifiableCurrentPushforward RectifiableCurrentOpenNeighbourhood
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  RectifiableNeighbourhoodRetract BoundaryRectifiabilityLocalReplacement
  IntegralClosureStatements IntegralClosureBall IntegralClosureUnconditional
  AdmissibleDeformationRectifiableIndex.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FlatChainLocalisationTransfer.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variables U V : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Hypothesis hV : forall x, V x -> norm_domain_interior NX V x.
Hypothesis hUV : forall x, U x -> V x.

(** Source for [flat_chain_localisation_identity_lipschitz]: supporting
    lemma for the passage between currents in U and in V implicit in
    Federer 4.2.27, p. 432: the inclusion of U into V is locally
    Lipschitzian (2.2.7, p. 64), so that 4.1.14, p. 371, applies. *)
Lemma flat_chain_localisation_identity_lipschitz :
  @is_locally_metric_lipschitz R XT XT U (fun x : X => x).
Proof.
apply: (@norm_class_one_locally_metric_lipschitz R X X NX NX hNX hNX U
  (fun x => x)).
apply: ((@norm_class_firstP R X X NX NX hNX hNX U (fun x => x)).1).
exact: (@current_open_identity_smooth R n U hU) 1%N.
Qed.

Local Notation hLocalId := flat_chain_localisation_identity_lipschitz.
Local Notation push m T hT := (@CurrentFlatLipschitzPushforward.value R h2
  n n m U V hU hV (fun x : X => x) hUV hLocalId T hT).
Local Notation res m T :=
  (@current_open_restriction R h2 n m U V hU hV hUV T).

(** Source for [flat_chain_localisation_push_restriction]: supporting
    lemma for Federer 4.2.27, p. 432 (passage between U and V): for a
    flat current T in U, the image of T under the inclusion of U into V
    (4.1.14, p. 371) restricts to T on U (4.1.10, p. 364). *)
Lemma flat_chain_localisation_push_restriction m
    (T : @current_space R h2 n U hU m)
    (hT : @is_flat_current R h2 n m U hU T) :
  res m (push m T hT) = T.
Proof.
have [K hK] := hT.
pose hId := @current_open_identity_smooth R n U hU.
rewrite (@CurrentFlatLipschitzPushforward.compact_value R h2 n n m U V hU hV
  (fun x : X => x) hUV hLocalId T hT K hK).
rewrite (@current_compact_lipschitz_pushforward_smooth R h2 n n m U V hU hV
  (fun x : X => x) hUV hLocalId K T hK hId).
pose hCompact := @flat_supported_current_compact R h2 n m U hU K T hK.
pose hProper := @current_compact_map_proper R h2 n n m U V hU T
  (fun x : X => x) hUV (norm_class_continuous (hId 0%N)) hCompact.
exact: (@current_compact_inclusion_restriction R h2 n U V hU hV hUV m T
  hCompact hId hProper).
Qed.

(** Source for [flat_chain_localisation_push_rectifiable]: supporting
    lemma for Federer 4.2.27, p. 432 (passage between U and V): the
    image of a rectifiable current in U under the inclusion of U into V
    is rectifiable in V (4.1.24, p. 380, "g_# R_(m,K)(U) c
    R_(m,g(K))(V)"). *)
Lemma flat_chain_localisation_push_rectifiable m
    (T : @current_space R h2 n U hU m)
    (hT : @is_flat_current R h2 n m U hU T) :
  @is_rectifiable_current R h2 n U hU m T ->
  @is_rectifiable_current R h2 n V hV m (push m T hT).
Proof.
move=> [K hK].
exists (@current_lipschitz_compact_image R n n U V hU (fun x : X => x) hUV
  hLocalId K).
exact: (@rectifiable_current_lipschitz_pushforward R h2 n n m U V hU hV
  (fun x : X => x) hUV hLocalId K T hT hK).
Qed.

(** Source for [flat_chain_localisation_push_support]: supporting lemma
    for Federer 4.2.27, p. 432: spt i_# T c spt T for the inclusion i
    (4.1.14, p. 371). *)
Lemma flat_chain_localisation_push_support m
    (T : @current_space R h2 n U hU m)
    (hT : @is_flat_current R h2 n m U hU T) :
  @current_support R h2 n V hV m (push m T hT) `<=`
    @current_support R h2 n U hU m T.
Proof.
move=> x hx.
have [y hy <-] := @current_flat_lipschitz_pushforward_support R h2 n n m U V
  hU hV (fun x : X => x) hUV hLocalId T hT x hx.
exact: hy.
Qed.
End FlatChainLocalisationTransfer.

Section FlatChainLocalisationAmbient.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation hUF := (fun (x : X) (_ : U x) => I).
Local Notation push m T hT := (@CurrentFlatLipschitzPushforward.value R h2
  n n m U Full hU hFull (fun x : X => x) hUF
  (@flat_chain_localisation_identity_lipschitz R n U hU) T hT).
Local Notation res m T :=
  (@current_open_restriction R h2 n m U Full hU hFull hUF T).

(** Source for [flat_chain_localisation_open_boundary_rectifiable]:
    Federer 4.2.16(2), p. 413, "R_(m+1,K)(R^n) cap {S: M(dS) < oo} =
    I_(m+1,K)(R^n)", carried over to an open subset U of R^n for the
    use in 4.2.27, p. 432: if S is a normal and rectifiable current in
    U, then dS is rectifiable in U.  Proof: the image S' of S in R^n
    under the inclusion is rectifiable and normal (4.1.14, 4.1.24), hence
    S' in I_(m+1)(R^n) by 4.2.16(2), so dS' = i_#(dS) is rectifiable in
    R^n and supported in a compact subset of U, and its restriction to U
    is dS. *)
Lemma flat_chain_localisation_open_boundary_rectifiable m
    (S : @current_space R h2 n U hU m.+1) :
  @is_normal_current R h2 n U hU m.+1 S ->
  @is_rectifiable_current R h2 n U hU m.+1 S ->
  @is_rectifiable_current R h2 n U hU m
    (@current_boundary R h2 n m U hU S).
Proof.
move=> hN hR.
have [hSF _] := @normal_current_is_flat_finite_mass R h2 n m.+1 U hU S hN.
have hBN := @normal_current_boundary R h2 n U hU m S hN.
have [hBF _] := @normal_current_is_flat_finite_mass R h2 n m U hU _ hBN.
pose S' := push m.+1 S hSF.
have hS'R : @is_rectifiable_current R h2 n Full hFull m.+1 S' :=
  @flat_chain_localisation_push_rectifiable R h2 n U Full hU hFull hUF m.+1
    S hSF hR.
have hS'N : @is_normal_current R h2 n Full hFull m.+1 S' :=
  @current_flat_lipschitz_pushforward_normal R h2 n n m.+1 U Full hU hFull
    (fun x : X => x) hUF (@flat_chain_localisation_identity_lipschitz R n U hU)
    S hSF hN.
have [_ hBM] := @normal_current_is_flat_finite_mass R h2 n m Full hFull _
  (@normal_current_boundary R h2 n Full hFull m S' hS'N).
have eB : @current_boundary R h2 n m Full hFull S' = push m _ hBF :=
  @current_flat_lipschitz_pushforward_boundary R h2 n n m U Full hU hFull
    (fun x : X => x) hUF (@flat_chain_localisation_identity_lipschitz R n U hU)
    S hSF hBF.
(* a compact neighbourhood E of spt S in U *)
have hNS := hN.2.
pose J := @Build_smooth_compact_set R X NX hNX U
  (@current_support R h2 n U hU m.+1 S)
  (fun x hx => hx.1) hNS.
have [E hE] := @smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) U hU J.
pose EF := @Build_smooth_compact_set R X NX hNX Full
  (smooth_compact_carrier E) (fun _ _ => I) (smooth_compact_is_compact E).
(* dS' in R_m(R^n) by 4.2.16(2) *)
have [K' hK'] := hS'R.
have [c0 [hc0 [hK'B _]]] := integral_closure_common_ball K' K'.
pose B := closed_ball_index (0 : X) c0.
have hRet := integral_closure_ball_retract (0 : X) hc0.
have hS'B : @is_rectifiable_current_supported_in R h2 n m.+1 Full hFull B S'.
  apply: (@rectifiable_neighbourhood_retract_index R h2 n Full hFull B hRet
    m.+1 S').2.
  split; first exact: hS'R.
  move=> x hx; apply: hK'B; apply: (rectifiable_current_support hK').
  exact: hx.
have hI := (@federer_4_2_16_2_unconditional R h2 n m B hRet S').1
  (conj hS'B hBM).
have hBR : @is_rectifiable_current R h2 n Full hFull m
    (@current_boundary R h2 n m Full hFull S') by exists B; exact: hI.2.
have hBE : @is_rectifiable_current_supported_in R h2 n m Full hFull EF
    (@current_boundary R h2 n m Full hFull S').
  apply: (@rectifiable_current_interior_index R h2 n Full hFull m EF _ hBR).
  move=> x hx; apply: hE.
  have hx' := @current_boundary_support_subset R h2 n m Full hFull S' x hx.
  exact: (@flat_chain_localisation_push_support R h2 n U Full hU hFull hUF
    m.+1 S hSF x hx').
(* restriction to U *)
have hEU : smooth_compact_carrier EF `<=` U := smooth_compact_in_domain E.
have hRes := @rectifiable_current_open_neighbourhood R h2 n m Full U hFull hU
  hUF EF hEU _ hBE.
exists (@current_compact_index_in_open R n Full U EF hEU).
move: hRes; rewrite eB.
by rewrite (@flat_chain_localisation_push_restriction R h2 n U Full hU hFull
  hUF m _ hBF).
Qed.
End FlatChainLocalisationAmbient.
