(** Federer (1969), 4.3.16, p. 456. A proper locally
    Lipschitzian image is continuous for the original local flat
    topology. The two witnesses are cut in one compact preimage. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  NormOpenDomainLaws NormBoundedLinearTopology FiniteCoordinates
  SmoothCompactSet SmoothCompactNeighbourhoods LipschitzUP LipschitzBasic OpenLocalLipschitzCompact
  ProperMapUP CurrentSpaces CurrentBoundary CurrentBoundarySupport CurrentMassSealed
  CurrentMassBasic CurrentSupportGeometry
  CurrentProperSupport CurrentProperOnContainingSet CurrentLocallyFlatBoundary
  CurrentLipschitzPushforwardSealed CurrentLipschitzPushforwardBasic
  CurrentLipschitzPushforwardBoundary CurrentFlatLipschitzPushforwardSealed
  CurrentLipschitzCompactImage CurrentNormalLipschitzMassBound
  FlatCurrentsUP FlatCurrentUnion MapSliceLocalFlat
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions IntegralCurrentLocalClasses
  RectifiableCurrentBasic RectifiableCurrentApproximationUP RectifiableCurrentPushforward
  AdmissibleDeformationRectifiableIndex
  FlatChainsModNuPushforward CurrentIntegralFlatCompactGerm
  LocalFlatCurrentNeighbourhood LocalFlatCurrentCompactWitness LocalFlatCurrentTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LocalFlatCurrentProperImage.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n p : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R p).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R p)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R p)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Variables (U : set X) (V : set Y).
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hV : forall y, V y -> norm_domain_interior NY V y).
Variable f : X -> Y.
Hypotheses (hI : forall x, U x -> V (f x))
  (hL : @is_locally_metric_lipschitz R XT YT U f).
Local Notation idU := (fun x (hx : U x) => hx).
Hypothesis hProper : is_proper_map (@current_map_on_containing_set R n p U V U idU f hI).
Local Notation CX d := (@current_space R h2 n U hU d).
Local Notation CY d := (@current_space R h2 p V hV d).
Local Notation LX d := (@is_locally_flat_current R h2 n d U hU).
Local Notation LY d := (@is_locally_flat_current R h2 p d V hV).
Local Notation SX d := (@current_support R h2 n U hU d).
Local Notation SY d := (@current_support R h2 p V hV d).
Local Notation MX d := (@CurrentMass.value R h2 n d U hU).
Local Notation MY d := (@CurrentMass.value R h2 p d V hV).
Local Notation bdX d := (@current_boundary R h2 n d U hU).
Local Notation bdY d := (@current_boundary R h2 p d V hV).
Local Notation RectX d := (@is_rectifiable_current R h2 n U hU d).
Local Notation RectY d := (@is_rectifiable_current R h2 p V hV d).

(** Source for [local_flat_proper_on_support]: the proper map
    hypothesis of Federer 4.3.16, p. 456, implies properness
    on the current support as in 4.1.7, p. 359. *)
Lemma local_flat_proper_on_support d (T : CX d) :
  @is_current_proper_on_support R h2 n p d U hU V T f hI.
Proof.
apply: (@current_proper_on_containing_set R n p U V U idU f hI h2 d hU T) _ hProper.
by move=> x hx; exact: hx.1.
Qed.
Local Notation hp d T := (@local_flat_proper_on_support d T).
Local Notation Img d T hT := (@CurrentLipschitzPushforward.value R h2 n p d U V
  hU hV f hI hL T hT (hp d T)).
Local Notation Law d T hT := (@CurrentLipschitzPushforward.laws R h2 n p d U V
  hU hV f hI hL T hT (hp d T)).

Local Lemma local_flat_image_subtract d (P Q : CX d) (hP : LX d P) (hQ : LX d Q) :
  exists hSub : LX d (P-Q), Img d (P-Q) hSub = Img d P hP - Img d Q hQ.
Proof.
pose S := (-1) *: Q + P.
pose hS := @locally_flat_current_linear_combination R h2 n d U hU (-1) Q P hQ hP.
have h := @current_lipschitz_pushforward_linear R h2 n p d U V hU hV f hI hL
  (-1) Q P hQ hP (hp d Q) (hp d P) (hp d S).
change (Img d S hS = (-1) *: Img d Q hQ + Img d P hP) in h.
have eS : S = P-Q by rewrite /S scaleN1r addrC.
have hSub : LX d (P-Q) by rewrite -eS.
exists hSub.
rewrite -(@current_lipschitz_pushforward_congruence R h2 n p d U V hU hV
  f hI hL S (P-Q) hS hSub (hp d S) (hp d (P-Q)) eS).
by rewrite h scaleN1r addrC.
Qed.

Local Lemma local_flat_image_rectifiable d (K : smooth_compact_set hNX U)
    (L : R) (T : CX d) (hT : LX d T) :
  RectX d T ->
  SX d T `<=` @interior XT (smooth_compact_carrier K) ->
  @is_metric_lipschitz_bound R XT YT (smooth_compact_carrier K) f L ->
  RectY d (Img d T hT) /\ (MY d (Img d T hT) <= (L^+d)%:E * MX d T)%E.
Proof.
move=> hTR hS hBound.
have hRK : @is_rectifiable_current_supported_in R h2 n d U hU K T.
  apply: (@rectifiable_current_interior_index R h2 n U hU d K T hTR)=> x hx.
  exact: ((@norm_domain_interior_neighbourhood R X NX hNX (smooth_compact_carrier K) x).2 (hS x hx)).
have hTK := @rectifiable_current_flat_supported R h2 n d U hU K T hRK.
pose hFlat : @is_flat_current R h2 n d U hU T := ex_intro _ K hTK.
rewrite (@current_lipschitz_pushforward_compact R h2 n p d U V hU hV
  f hI hL T hT (hp d T) hFlat).
pose J := @current_lipschitz_compact_image R n p U V hU f hI hL K.
pose S := @CurrentFlatLipschitzPushforward.value R h2 n p d U V hU hV f hI hL T hFlat.
split.
  exists J; exact: (@rectifiable_current_lipschitz_pushforward R h2 n p d U V hU hV
    f hI hL K T hFlat hRK).
apply: (@current_flat_lipschitz_image_mass_bound R h2 n p d U V hU hV f hI hL K T S L hTK
  (rectifiable_current_is_flat_finite_mass hTR).2 _ hBound).
exact: (@CurrentFlatLipschitzPushforward.laws R h2 n p d U V hU hV f hI hL T hFlat).2 K hTK.
Qed.

(** Source for [local_flat_image_near_on_compact]: the estimate for the
    proper-map statement in Federer 4.3.16, p. 456. Apply the
    compact rectifiable image and its mass bound (4.1.24, p. 380
    and 4.1.14, pp. 370–371) to the cut residual and filling.
    The specified compact preimage region permits a common
    estimate for the rescaled maps on p. 457. *)
Lemma local_flat_image_near_on_compact d (W : set YT) (O : set XT)
    (K : smooth_compact_set hNX U) (delta L : R) :
  open O -> closure O `<=` @interior XT (smooth_compact_carrier K) ->
  (forall x, U x -> W (f x) -> O x) ->
  1 <= L -> @is_metric_lipschitz_bound R XT YT (smooth_compact_carrier K) f L ->
  forall (T S : CX d) (hT : LX d T) (hS : LX d S),
    @local_flat_current_near R h2 n d U hU O (delta/L^+d.+1) (S-T) ->
    @local_flat_current_near R h2 p d V hV W delta (Img d S hS - Img d T hT).
Proof.
move=> hO hOK' hWO hL1 hLip' T S hT hS hNear.
pose c := L^+d.+1.
have hL0 : 0 < L := lt_le_trans ltr01 hL1.
have hc : 0 < c := exprn_gt0 _ hL0.
have [hST hImgST] := local_flat_image_subtract hS hT.
pose Q := S-T.
rewrite -hImgST.
have [D [E [hD [hE [hMass [hOff hSupport]]]]]] :=
  (@federer_4_3_16_compact_witness R h2 n d U hU O hO (delta/c) Q).1 hNear.
have hLoc j (P : CX j) : RectX j P -> LX j P.
  move=> hP; exact: (@map_slice_flat_locally_flat R h2 n U hU j P
    (rectifiable_current_is_flat_finite_mass hP).1).
pose hDL := hLoc _ D hD.
pose hEL := hLoc _ E hE.
have [hDRect hDMass] := local_flat_image_rectifiable hDL hD
  (fun x hx => hOK' x (hSupport x (or_introl hx))) hLip'.
have [hERect hEMass] := local_flat_image_rectifiable hEL hE
  (fun x hx => hOK' x (hSupport x (or_intror hx))) hLip'.
exists (Img d D hDL), (Img d.+1 E hEL); split=> //; split=> //; split.
- have hDM : (MY d (Img d D hDL) <= c%:E * MX d D)%E.
    have hPower : ((L^+d)%:E <= c%:E)%E.
      by rewrite lee_fin; exact: (@ler_weXn2l R L hL1 d d.+1 (leqnSn d)).
    exact: (le_trans hDMass (lee_wpmul2r (current_mass_nonnegative D) hPower)).
  apply: le_lt_trans (leeD hDM hEMass) _.
  rewrite -(ge0_muleDr _ (current_mass_nonnegative D) (current_mass_nonnegative E)).
  have hcF : (c%:E \is a fin_num)%E by [].
  have hcE : (0 < c%:E)%E by rewrite lte_fin.
  have eδ : (c%:E * (delta/c)%:E)%E = delta%:E.
    by rewrite -EFinM mulrC divfK ?gt_eqF.
  by rewrite -eδ (lte_pmul2l hcF hcE).
- have [h1 e1] := local_flat_image_subtract hST hDL.
  have hEB := @locally_flat_current_boundary R h2 n d U hU E hEL.
  have [h2' e2] := local_flat_image_subtract h1 hEB.
  have e3 := @current_lipschitz_pushforward_boundary R h2 n p d U V hU hV f hI hL
    E hEL (hp d.+1 E) (hp d (bdX d E)).
  have e3' : bdY d (Img d.+1 E hEL) = Img d (bdX d E) hEB.
    rewrite e3.
    apply: (@current_lipschitz_pushforward_congruence R h2 n p d U V hU hV f hI hL).
    reflexivity.
  change (SY d (Img d Q hST - Img d D hDL - bdY d (Img d.+1 E hEL)) `<=` ~` W).
  have eRes : Img d (Q-D-bdX d E) h2' =
      Img d Q hST - Img d D hDL - bdY d (Img d.+1 E hEL).
    transitivity (Img d (Q-D) h1 - Img d (bdX d E) hEB); first exact e2.
    by rewrite e1 e3'.
  rewrite -eRes.
  move=> y /(@current_lipschitz_pushforward_support R h2 n p d U V hU hV f hI hL
    (Q-D-bdX d E) h2' (hp d (Q-D-bdX d E))) [x hx <-] hy.
  exact: hOff x hx (hWO x hx.1 hy).
Qed.

(** Source for [local_flat_current_proper_image_near]: the proper
    preimage of a compact target region in Federer 4.3.16, p. 456. *)
Theorem local_flat_current_proper_image_near d (W : set YT) delta :
  @local_flat_neighbourhood_index R p V (W,delta) ->
  exists (O : set XT) (eps : R),
    @local_flat_neighbourhood_index R n U (O,eps) /\
    forall (T S : CX d) (hT : LX d T) (hS : LX d S),
      @local_flat_current_near R h2 n d U hU O eps (S-T) ->
      @local_flat_current_near R h2 p d V hV W delta (Img d S hS - Img d T hT).
Proof.
move=> [hW [hWC [hWV hd]]].
pose J := @Build_smooth_compact_set R Y NY hNY V (closure W) hWV hWC.
have hPre := @current_containing_proper_compact_preimage R n p U V U idU f hI hProper J.
pose J0 := @Build_smooth_compact_set R X NX hNX U
  [set x | U x /\ closure W (f x)] (fun x hx => hx.1) hPre.
have [K0 hK0] := @smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) U hU J0.
have [K hK] := @smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) U hU K0.
pose O := @interior XT (smooth_compact_carrier K0).
have hO : open O := open_interior _.
have hOK : @closure XT O `<=` smooth_compact_carrier K0.
  have hClosed : @closed XT (smooth_compact_carrier K0) :=
    compact_closed (@metric_hausdorff R XT) (smooth_compact_is_compact K0).
  have h := @closureS XT _ _ (@interior_subset XT (smooth_compact_carrier K0)).
  by rewrite -((@closure_id XT _).1 hClosed) in h.
have hCO : compact (closure O) := @subclosed_compact XT (closure O)
  (smooth_compact_carrier K0) (@closed_closure XT O) (smooth_compact_is_compact K0) hOK.
have hOU : closure O `<=` U := subset_trans hOK (smooth_compact_in_domain K0).
have hOK' : closure O `<=` @interior XT (smooth_compact_carrier K).
  move=> x hx.
  exact: ((@norm_domain_interior_neighbourhood R X NX hNX (smooth_compact_carrier K) x).1
    (hK x (hOK x hx))).
have hWO x : U x -> W (f x) -> O x.
  move=> hx hfX.
  exact: ((@norm_domain_interior_neighbourhood R X NX hNX (smooth_compact_carrier K0) x).1
    (hK0 x (conj hx (subset_closure hfX)))).
have [l [hl hLip]] := @norm_open_local_lipschitz_compact R X Y NX NY hNX hNY
  U f (smooth_compact_carrier K) hU hL (smooth_compact_is_compact K) (smooth_compact_in_domain K).
pose L := Num.max 1 l.
have hL1 : 1 <= L by rewrite /L le_max lexx.
have hL0 : 0 < L := lt_le_trans ltr01 hL1.
have hLip' : @is_metric_lipschitz_bound R XT YT (smooth_compact_carrier K) f L.
  split; first exact: ltW hL0.
  move=> x y hx hy; apply: le_trans (hLip.2 x y hx hy) _.
  apply: ler_wpM2r; first exact: mdist_ge0.
  by rewrite /L le_max lexx orbT.
pose c := L^+d.+1.
have hc : 0 < c := exprn_gt0 _ hL0.
have he : 0 < delta/c := divr_gt0 hd hc.
exists O, (delta/c); split; first by repeat split.
exact: (@local_flat_image_near_on_compact d W O K delta L hO hOK' hWO hL1 hLip').
Qed.

Local Lemma local_flat_image_global_integral d (T : CX d) (hT : LX d T) :
  @is_integral_flat_current R h2 n U hU d T ->
  @is_integral_flat_current R h2 p V hV d (Img d T hT).
Proof.
move=> [K hK].
have hFlat := @integral_flat_current_is_flat R h2 n d U hU T (ex_intro _ K hK).
rewrite (@current_lipschitz_pushforward_compact R h2 n p d U V hU hV
  f hI hL T hT (hp d T) hFlat).
exists (@current_lipschitz_compact_image R n p U V hU f hI hL K).
exact: (@nu_flat_push_integral_flat R h2 n p U V hU hV f hI hL K d T hFlat hK).
Qed.

(** Source for [local_flat_image_integral_class]: the proper image
    in Federer 4.3.16, p. 456, still belongs to the original local
    integral flat group. Patch one compact representative over the
    compact preimage of the target point. *)
Theorem local_flat_image_integral_class d (T : CX d)
    (hT : @is_locally_integral_flat_current R h2 n U hU d T) :
  @is_locally_integral_flat_current R h2 p V hV d
    (Img d T (locally_integral_flat_current_is_locally_flat hT)).
Proof.
move=> y hy.
pose J := @Build_smooth_compact_set R Y NY hNY V [set y]
  (fun _ hx => eq_ind_r V hy hx) (@compact_set1 YT y).
have hPre := @current_containing_proper_compact_preimage R n p U V U idU f hI hProper J.
pose K := @Build_smooth_compact_set R X NX hNX U
  [set x | U x /\ [set y] (f x)] (fun _ hx => hx.1) hPre.
have [Q [hQ hOff]] := @integral_flat_compact_germ R h2 n d U hU T K hT.
pose hTL := locally_integral_flat_current_is_locally_flat hT.
pose hQL := locally_integral_flat_current_is_locally_flat (global_integral_flat_current_is_local hQ).
exists (Img d Q hQL); split; first exact: local_flat_image_global_integral hQL hQ.
have [hD eD] := local_flat_image_subtract hTL hQL.
change (~ SY d (Img d T hTL-Img d Q hQL) y).
rewrite -eD.
move=> /(@current_lipschitz_pushforward_support R h2 n p d U V hU hV
  f hI hL (T-Q) hD (hp d (T-Q))) [x hx e].
exact: (@hOff x hx (conj hx.1 e)).
Qed.

Variable d : nat.
Local Notation GX := (@local_flat_current_group R h2 n d U hU).
Local Notation GY := (@local_flat_current_group R h2 p d V hV).

(** Source for [local_flat_current_proper_image]: the induced map of
    the local integral flat groups in Federer 4.3.16, p. 456. *)
Definition local_flat_current_proper_image (T : GX) : GY :=
  @LocalFlatCurrent R h2 p d V hV
    (Img d (local_flat_current_value T)
      (locally_integral_flat_current_is_locally_flat (local_flat_current_class T)))
    (@local_flat_image_integral_class d (local_flat_current_value T) (local_flat_current_class T)).

(** Source for [federer_4_3_16_proper_map_continuous]: continuity of
    the homomorphism in Federer 4.3.16, p. 456. *)
Theorem federer_4_3_16_proper_map_continuous : continuous local_flat_current_proper_image.
Proof.
move=> T A [[W delta] hW hA].
have [O [eps [hO hNear]]] := @local_flat_current_proper_image_near d W delta hW.
exists (O,eps)=> // S hS; apply: hA.
exact: (@hNear (local_flat_current_value T) (local_flat_current_value S)
  (locally_integral_flat_current_is_locally_flat (local_flat_current_class T))
  (locally_integral_flat_current_is_locally_flat (local_flat_current_class S)) hS).
Qed.

(** Source for [federer_4_3_16_proper_map_additive]: the homomorphism
    in Federer 4.3.16, p. 456, uses the image law of 4.1.14, p. 371. *)
Theorem federer_4_3_16_proper_map_additive (S T : GX) :
  local_flat_current_proper_image (local_flat_group_add S T) =
  local_flat_group_add (local_flat_current_proper_image S) (local_flat_current_proper_image T).
Proof.
apply: local_flat_current_group_ext.
pose Q := local_flat_current_value S.
pose P := local_flat_current_value T.
pose hQ := locally_integral_flat_current_is_locally_flat (local_flat_current_class S).
pose hP := locally_integral_flat_current_is_locally_flat (local_flat_current_class T).
have e : 1 *: Q + P = Q+P by rewrite scale1r.
pose hSum := locally_integral_flat_current_is_locally_flat
  (local_flat_current_class (local_flat_group_add S T)).
pose hLin := @locally_flat_current_linear_combination R h2 n d U hU 1 Q P hQ hP.
have hImg := @current_lipschitz_pushforward_linear R h2 n p d U V hU hV f hI hL
  1 Q P hQ hP (hp d Q) (hp d P) (hp d (1*:Q+P)).
change (Img d (1*:Q+P) hLin = 1*:Img d Q hQ + Img d P hP) in hImg.
have hEq := @current_lipschitz_pushforward_congruence R h2 n p d U V hU hV f hI hL
  (1*:Q+P) (Q+P) hLin hSum (hp d (1*:Q+P)) (hp d (Q+P)) e.
change (Img d (Q+P) hSum = Img d Q hQ + Img d P hP).
by rewrite -hEq hImg scale1r.
Qed.
End LocalFlatCurrentProperImage.
