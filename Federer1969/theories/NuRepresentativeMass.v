(** Federer (1969), 4.2.26, p. 430. The mass of a representative
    agrees with its mass modulo nu. Approximation by 4.2.20 brings
    the current to the finite affine family case. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology ring div.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm NormMetric NormDifferentialUP HilbertFormCompactness
  SmoothCompactSet
  LipschitzUP LipschitzBasic AffineSubspaceSpace
  CurrentSpaces CurrentMassSealed CurrentMassBasic CurrentMassFiniteAlgebra
  CurrentSliceFlatLength
  CurrentIntegrationCriterion CurrentFiniteMassRepresentation
  CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws CurrentVariationSubadditive
  RectifiableCurrentPushforward RectifiableCurrentCharacterisation
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions PolyhedralCurrentUnion
  CurrentLipschitzCompactImage CurrentFlatLipschitzPushforwardSealed
  CurrentFlatSupportSectionRecovery FlatChainsModNuMass
  FlatChainsModNuMassApprox FlatChainsModNuSlice FlatChainsModNuPushforward
  MeasureUP MeasureBasic MeasureAlmostBasic MeasureRestriction
  MeasurePushforward
  NormalTopCoefficient NuMassPushBound NuRepresentativeDefinition
  NuRepresentativeFlatteningApproximation NuRepresentativeFlatteningTolerance
  NuRepresentativeLipschitzVariation NuRepresentativeRounding
  NuRepresentativePolyhedralPlanes NuRepresentativePlaneFamily
  NuRepresentativePlaneRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuRepresentativeMass.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation hU := (@normal_top_base_interior R n).
Local Notation C := (@current_space R h2 n setT hU m).
Local Notation rep := (@is_integration_representable_current R h2 n m setT hU).
Local Notation rect := (@is_rectifiable_current R h2 n setT hU m).
Local Notation spt := (@current_support R h2 n setT hU m).
Local Notation massBase := (@CurrentMass.value R h2 n m setT hU).
Local Notation Mnu := (@nu_mass R h2 n setT hU nu m).
Local Notation Gamma T hT :=
  (@CurrentOpenAmbientVariation.value R h2 n m setT hU T hT).
Local Notation hImage := (fun (_ : X) (_ : True) => Logic.I).
Local Notation Push f hf :=
  (@CurrentFlatLipschitzPushforward.value R h2 n n m setT setT hU hU
    f hImage hf).

(** Source for [nu_representative_mass_le]: the inequality
    M^nu <= M for a rectifiable current, as used in Federer
    4.2.26, p. 430, in the global compact-support formulation. *)
Local Lemma nu_representative_mass_le (T : C) :
  rect T -> (Mnu T <= massBase T)%E.
Proof. by move=> [K hK]; exact: (@nu_mass_le_rect_mass R h2 n setT hU nu K m
  T hK). Qed.

(** Source for [nu_flattening_remainder_bound]: the mass outside
    the support cover of the polyhedral approximation in Federer
    4.2.26, p. 430, is bounded by the mass of its error. *)
Local Lemma nu_flattening_remainder_bound (T P : C) (hT : rep T)
    (H : set XT) (hH : closed H) :
  rect T -> rect P -> spt P `<=` H ->
  (massBase (T - @nu_closed_restriction R h2 n m T hT H hH)%R
    <= massBase (T-P)%R)%E.
Proof.
move=> hTR hPR hSup.
pose S := @nu_closed_restriction R h2 n m T hT H hH.
pose D := (T - S)%R.
pose Z := (T - P)%R.
have hSR := @nu_closed_restriction_rectifiable R h2 n m T hT H hH hTR.
have hDR := @nu_flat_global_rect_sub R h2 n setT hU m T S hTR hSR.
have hZR := @nu_flat_global_rect_sub R h2 n setT hU m T P hTR hPR.
pose hD := @current_finite_mass_representation R h2 n m setT hU D
  (rectifiable_current_is_flat_finite_mass hDR).2.
pose hZ := @current_finite_mass_representation R h2 n m setT hU Z
  (rectifiable_current_is_flat_finite_mass hZR).2.
pose hP := @current_finite_mass_representation R h2 n m setT hU P
  (rectifiable_current_is_flat_finite_mass hPR).2.
have e : Z + P = T by rewrite /Z subrK.
have hSum : rep (Z+P) by rewrite e.
have hTrans : Gamma (Z+P) hSum (~` H) = Gamma T hT (~` H).
  move: hSum; rewrite e => hSum.
  by rewrite (Prop_irrelevance hSum hT).
have hNull : Gamma P hP (~` H) = 0%E.
  apply: (@measure_null_subset R XT _ (current_open_ambient_variation_measure
  hP)
    _ _ _ (current_open_ambient_variation_carried hP)).
  exact: subsetC hSup.
have hSub := @current_variation_subadditive R h2 n m setT hU
  Z P hZ hP hSum (@set_val XT setT @^-1` (~` H)).
have hAmb : (Gamma (Z+P) hSum (~` H) <=
    Gamma Z hZ (~` H) + Gamma P hP (~` H))%E.
  rewrite !current_open_ambient_variation_actual /measure_pushforward.
  exact: hSub.
rewrite hTrans hNull adde0 in hAmb.
change (massBase D <= massBase Z)%E.
rewrite -(@current_open_ambient_variation_total R h2 n m setT hU D hD)
  (@nu_closed_restriction_remainder_variation R h2 n m T hT H hH hD)
  /measure_restrict setIT
  -(@current_open_ambient_variation_total R h2 n m setT hU Z hZ).
exact: (le_trans hAmb (measure_mono
  (current_open_ambient_variation_measure hZ) (subsetT _))).
Qed.

(** Source for [federer_4_2_26_representative_mass]: every
    rectifiable representative in the whole Euclidean space
    minimizes mass in the quotient, Federer 4.2.26, p. 430. *)
Theorem federer_4_2_26_representative_mass (T : C) :
  (0 < nu)%N -> @nu_representative R h2 n setT hU nu m T ->
  Mnu T = massBase T.
Proof.
move=> hNu hRep.
have hRect := hRep.1.
have [hTF hFinite] := rectifiable_current_is_flat_finite_mass hRect.
have hTIF := rectifiable_current_is_integral_flat hRect.
have [a [_ eA]] := current_finite_mass_value hFinite.
have hUpper := nu_representative_mass_le hRect.
have hNu0 := @nu_mass_ge0 R h2 n setT hU nu m T.
have hNuFin : (Mnu T < +oo)%E := le_lt_trans hUpper hFinite.
pose b := fine (Mnu T).
have eB : Mnu T = b%:E.
  symmetry; apply: fineK; by rewrite (ge0_fin_numE hNu0).
have hb : 0 <= b by move: hNu0; rewrite eB lee_fin.
apply/eqP; rewrite eq_le hUpper /=.
rewrite leNgt; apply/negP.
rewrite eB eA lte_fin => hGap.
have [e [he _ hRound hStrict]] :=
  @nu_flattening_tolerance R m nu a b hb hGap.
have [P [f [g [hf [hP hLipF hLipG [hgf hfg] hError]]]]] :=
  @nu_representative_flattening_approximation R h2 n m T hTF e hRect he.
pose L := 1 + e.
pose x := L ^+ m.
pose err := x * e + e.
have hL : 0 < L by rewrite /L addr_gt0.
have hx : 0 <= x by rewrite /x exprn_ge0 ?ltW.
have hg : @is_locally_metric_lipschitz R XT XT setT g :=
  metric_lipschitz_is_local (ex_intro _ _ (conj hL hLipG)).
pose Q := Push f hf T hTF.
have hQR : rect Q.
  have [I0 hR] := hRect.
  exists (@current_lipschitz_compact_image R n n setT setT hU
    f hImage hf I0).
  exact: rectifiable_current_lipschitz_pushforward hR.
have [hQ hVariation] :=
  @nu_representative_lipschitz_variation R h2 n m nu f g hf T hTF L
    hRep hL hgf hfg hLipF hLipG.
have hRound' : x * (nu%:R / 2) * x < ((nu %/ 2).+1)%:R.
  have -> : x * (nu%:R / 2) * x = x ^+ 2 * (nu%:R / 2).
    rewrite expr2; ring.
  exact: hRound.
have hC0 : (0 : R) <= nu%:R / 2 by rewrite divr_ge0 ?ler0n.
have hK0 := mulr_ge0 (mulr_ge0 hx hC0) hx.
have hQRep := @nu_representative_bound_round R h2 n m setT hU nu Q hQ
  (x * (nu%:R / 2) * x) hNu hQR
  hK0 hRound' hVariation.
have [D [hPlanes hPSup]] := @nu_polyhedral_affine_cover R h2 n m P hP.
pose H : set XT := @nu_affine_family_union R n D.
have hH : @closed XT H := @nu_affine_family_union_closed R n m D hPlanes.
pose S := @nu_closed_restriction R h2 n m Q hQ H hH.
pose V := (Q-S)%R.
have [hSRep hVRep] :=
  @nu_closed_restriction_representative R h2 n m Q hQ H hH nu hQRep.
have hSSup := @nu_closed_restriction_support R h2 n m Q hQ H hH.
have eS := @federer_4_2_26_representative_affine_family_mass R h2 n m nu
  S D hNu hSRep hPlanes hSSup.
have hPR := integral_current_is_rectifiable
  (integral_polyhedral_current_is_integral hP).
have hVBound : (massBase V <= err%:E)%E.
  apply: le_trans (@nu_flattening_remainder_bound Q P hQ H hH hQR hPR hPSup) _.
  exact: hError.
have hNuQ : (Mnu Q <= x%:E * b%:E)%E.
  rewrite -eB.
  exact: (@federer_4_2_26_mass_pushforward_bound R h2 n n setT setT hU hU
    f hImage hf nu m T hTF L hTIF hLipF).
have hQSplit : Q = S + V by rewrite /V addrC subrK.
have hSSplit : S = Q + (-V) by rewrite /V opprB [Q + _]addrC subrK.
have hVR : rect (-V).
  rewrite /V opprB; exact: nu_flat_global_rect_sub hSRep.1 hQR.
have hNuV : (Mnu (-V)%R <= err%:E)%E.
  apply: le_trans (nu_representative_mass_le hVR) _.
  by rewrite current_mass_negate.
have hNuS : (Mnu S <= x%:E * b%:E + err%:E)%E.
  have hSub := @federer_4_2_26_mass_subadditive R h2 n setT hU nu m
    Q (-V) (rectifiable_current_is_integral_flat hQR)
    (rectifiable_current_is_integral_flat hVR).
  rewrite -hSSplit in hSub.
  exact: (le_trans hSub (leeD hNuQ hNuV)).
have hMQ : (massBase Q <= x%:E * b%:E + err%:E + err%:E)%E.
  have hSub := @current_mass_subadditive R h2 n m setT hU S V.
  rewrite -hQSplit -eS in hSub.
  exact: (le_trans hSub (leeD hNuS hVBound)).
have [J hJR] := hQR.
pose hQF := (@CurrentFlatLipschitzPushforward.laws R h2 n n m
  setT setT hU hU f hImage hf T hTF).1.
have hJ : @is_metric_lipschitz_bound R XT XT (smooth_compact_carrier J) g L.
  split; first exact: hLipG.1.
  move=> u v _ _; exact: hLipG.2 u v I I.
have hBack := @nu_flat_push_mass R h2 n n setT setT hU hU g hImage hg
  J m Q hQF L hJR hJ.
have eBack : Push g hg Q hQF = T :=
  @current_flat_support_section_recovery R h2 n n m setT setT hU hU
    f g hImage hImage hf hg T hTF (fun z _ => hgf z).
rewrite eBack eA -/x in hBack.
have hxE : (0 <= x%:E)%E by rewrite lee_fin.
have hContr := le_trans hBack (lee_wpmul2l hxE hMQ).
change (is_true (a%:E <= ((x * (x * b + err + err))%R)%:E)%E)
  in hContr.
rewrite lee_fin in hContr.
have eR : x * (x * b + err + err) = x ^+ 2 * b + 2 * x * err.
  rewrite expr2; ring.
rewrite eR in hContr.
by move: hStrict; rewrite -/L -/x -/err ltNge hContr.
Qed.
End NuRepresentativeMass.
