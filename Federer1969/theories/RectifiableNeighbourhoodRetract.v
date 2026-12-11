(** Federer (1969), 4.1.29, p. 386: membership in R_(m,K)(U)
    for compact Lipschitz neighbourhood retracts. Use 4.1.28(2) on
    a compact neighbourhood of K inside the domain of a retraction.
    Restrict the current to that domain and push it forward by the
    retraction. On the support this map is the inclusion, so 4.1.15,
    p. 372, identifies the image with the original current. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals topology.
From Federer Require Import Hom LinearBasis RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology NormRegularity NormClassOneUP NormLocalLipschitzScalarProduct
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates LipschitzUP LipschitzBasic SmoothCompactSet SmoothCompactNeighbourhoods
  CurrentSpaces CurrentSupportGeometry CurrentOpenRestriction CurrentOpenRestrictionSupport
  CurrentLipschitzCompactImage FlatCurrentsUP CurrentFlatOpenRestriction
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzSupportAgreement
  CurrentOpenIdentitySmooth CurrentCompactMapProper CurrentCompactPushforwardAlgebra
  CurrentFlatSmoothPushforward RectifiableCurrentApproximationUP IntegralCurrentClassesUP
  RectifiableCurrentBasic RectifiableCurrentPushforward IntegralCurrentMonotone
  RectifiableCurrentCharacterisationUP RectifiableCurrentCharacterisation
  LipschitzNeighbourhoodRetractUP LipschitzNeighbourhoodRetractBasic
  RectifiableCurrentOpenNeighbourhood ZeroRectifiableCompactIndex.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RectifiableNeighbourhoodRetract.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable K : smooth_compact_set hNX U.
Local Notation A := (smooth_compact_carrier K).
Hypothesis hRetract : @is_metric_lipschitz_neighbourhood_retract R XT U A.

(** Source for [rectifiable_positive_retract_index]: the nontrivial
    inclusion of 4.1.29, p. 386, in the positive degrees of 4.1.28.
    Condition (2) gives a compact index within the retraction domain,
    even when the compact index in the definition of R_m(U) is larger. *)
Theorem rectifiable_positive_retract_index m (hPositive : (0 < m)%N)
    (T : @current_space R h2 n U hU m) :
  @is_rectifiable_current R h2 n U hU m T ->
  @current_support R h2 n U hU m T `<=` A ->
  @is_rectifiable_current_supported_in R h2 n m U hU K T.
Proof.
move=> hT hSupport.
have [W [r [hG hLip]]] := hRetract.
pose hWU := @metric_neighbourhood_retraction_in_ambient R XT U A W r hG.
pose hKW := @metric_neighbourhood_retraction_contains R XT U A W r hG.
pose hRange := @metric_neighbourhood_retraction_range R XT U A W r hG.
have hUOpen : @open XT U.
  rewrite openE => x hx.
  exact: (@norm_domain_interior_neighbourhood R X NX hNX U x).1 (@hU x hx).
have hWOpen : @open XT W.
  have [O [hO ->]] := @metric_neighbourhood_retraction_relative_open R XT U A W r hG.
  exact: openI hUOpen hO.
have hW : forall x, W x -> norm_domain_interior NX W x.
  move=> x hx; apply: (@norm_domain_interior_neighbourhood R X NX hNX W x).2.
  exact: open_nbhs_nbhs (conj hWOpen hx).
pose KW := @current_compact_index_in_open R n U W K hKW.
have [E hInterior] := @smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) W hW KW.
have hEU : smooth_compact_carrier E `<=` U.
  move=> x hx; exact: (@hWU x (smooth_compact_in_domain E x hx)).
pose J := @current_compact_index_in_open R n W U E hEU.
have hJW : smooth_compact_carrier J `<=` W := smooth_compact_in_domain E.
have hInteriorJ : forall x, @current_support R h2 n U hU m T x ->
    norm_domain_interior NX (smooth_compact_carrier J) x.
  move=> x hx; exact: (@hInterior x (hSupport x hx)).
have hCompact := @current_support_compact_bound R h2 n m U hU K T hSupport.
have hEvery := (@federer_4_1_28 R h2 n m U hU T hCompact hPositive).1.1 hT.
have hTJ : @is_rectifiable_current_supported_in R h2 n m U hU J T :=
  @hEvery J hInteriorJ.
pose JW := @current_compact_index_in_open R n U W J hJW.
pose S := @current_open_restriction R h2 n m W U hW hU hWU T.
have hSRect := @rectifiable_current_open_neighbourhood R h2 n m U W hU hW
  hWU J hJW T hTJ.
have hSFlat := @rectifiable_current_flat_supported R h2 n m W hW JW S hSRect.
have hSGlobal : @is_flat_current R h2 n m W hW S by exists JW.
have hSCompact := @flat_supported_current_compact R h2 n m W hW JW S hSFlat.
pose hImage := fun x (hx : W x) => smooth_compact_in_domain K (r x) (@hRange x hx).
pose hLocal := @metric_lipschitz_is_local R XT XT W r hLip.
pose rJ := @current_lipschitz_compact_image R n n W U hW r hImage hLocal JW.
pose P := @CurrentFlatLipschitzPushforward.value R h2 n n m W U hW hU
  r hImage hLocal S hSGlobal.
have hPRect := @rectifiable_current_lipschitz_pushforward R h2 n n m W U hW hU
  r hImage hLocal JW S hSGlobal hSRect.
have hrJK : smooth_compact_carrier rJ `<=` A.
  rewrite /rJ current_lipschitz_compact_image_carrier.
  move=> x [y hy <-]; exact: (@hRange y (smooth_compact_in_domain JW y hy)).
have hPK := @rectifiable_current_compact_monotone R h2 n U hU rJ K hrJK m P hPRect.
have hAgree : forall x, @current_support R h2 n W hW m S x -> r x = x.
  move=> x hx; apply: (@metric_neighbourhood_retraction_fixed R XT U A W r hG x).
  apply: (hSupport x).
  exact: (@current_open_restriction_support_subset R h2 n m W U hW hU hWU T x hx).
pose hId := @current_open_identity_smooth R n W hW.
pose hIdLocal := @norm_class_one_locally_metric_lipschitz R X X NX NX hNX hNX
  W (fun x : X => x)
  ((@norm_class_firstP R X X NX NX hNX hNX W (fun x : X => x)).1 (hId 1%N)).
have hSame := @current_flat_lipschitz_support_agreement R h2 n n m W U hW hU
  r (fun x : X => x) hImage hWU hLocal hIdLocal S hSGlobal hAgree.
pose hIdProper := @current_compact_map_proper R h2 n n m W U hW S
  (fun x : X => x) hWU (norm_class_continuous (hId 0%N)) hSCompact.
have hSmooth := @current_flat_lipschitz_pushforward_smooth R h2 n n m W U hW hU
  (fun x : X => x) hWU hIdLocal S hSGlobal hId hIdProper.
have hTFlat := @rectifiable_current_flat_supported R h2 n m U hU J T hTJ.
have hRecover := @flat_current_neighbourhood_inclusion_recovery R h2 n m
  U W hU hW hWU J hJW T hTFlat hSCompact.
have hPT : P = T := eq_trans hSame (eq_trans hSmooth hRecover).
by rewrite -hPT.
Qed.

(** Source for [rectifiable_neighbourhood_retract_index]: all degrees
    of R_(m,K)(U) = R_m(U) intersect {T : spt T is contained in K},
    4.1.29, p. 386. The signed point formula gives the zero degree,
    also for empty K. *)
Theorem rectifiable_neighbourhood_retract_index m (T : @current_space R h2 n U hU m) :
  @is_rectifiable_current_supported_in R h2 n m U hU K T <->
  @is_rectifiable_current R h2 n U hU m T /\
    @current_support R h2 n U hU m T `<=` A.
Proof.
case: m T => [|j] T.
- exact: (@rectifiable_zero_compact_index_iff R h2 n U hU K T).
- split.
  + move=> hT; split; first by exists K.
    exact: (@rectifiable_current_support R h2 n j.+1 U hU K T hT).
  + move=> [hT hSupp].
    exact: (@rectifiable_positive_retract_index j.+1 (ltn0Sn j) T hT hSupp).
Qed.
End RectifiableNeighbourhoodRetract.
