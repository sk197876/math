(** Federer (1969), 4.2.26, pp. 425-426: "In case K is a Lipschitz
    neighborhood retract, the map represented by the lower horizontal
    arrow is a monomorphism; it is not known whether this is true for
    all K."  The lower arrow F^nu_(m,K)(U) -> F^nu_m(U) of the diagram
    on p. 425 is [nu_flat_factor_inclusion] (FlatChainsModNuCongruence.v)
    and "Lipschitz neighbourhood retract" is the predicate of 4.1.29,
    p. 386, [is_metric_lipschitz_neighbourhood_retract], with a
    neighbourhood W of K relatively open in U and a Lipschitzian
    retraction r of W onto K.
    Proof (no proof is printed).  If T in F_(m,K)(U) and F^nu_E(T) = 0
    for a compact E, then F^nu_(K u E)(T) = 0, and the localisation
    bound of p. 424 (FlatChainsModNuLocalisation.v) gives F^nu_J(T) = 0
    for a closed delta-tube J of K lying in W.  The restriction of
    a decomposition T = A + dS + nu Q (A, S, Q supported in J) to the
    open set W, as in the proof of 4.1.29, is a decomposition in W with
    no larger masses ([nu_flat_size_open_transfer]); the pushforward
    bound of p. 424 for r: W -> U and Lip(r|J) carries it to
    r_#(T restricted W) = T, with supports in r(J) c K, as in 4.1.29.
    Hence F^nu_K(T) = 0. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology ereal lra.
From Federer Require Import Hom Bilinear LinearBasis RealNormUP NormMetric
  NormDifferentialUP NormBoundedLinearTopology NormRegularity NormClassOneUP
  NormLocalLipschitzScalarProduct InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates LipschitzUP
  LipschitzBasic LipschitzConstant VectorSetSum EuclideanClosedSupportTube
  SmoothCompactSet SmoothCompactNeighbourhoods CurrentSpaces CurrentBoundary
  CurrentSupportGeometry CurrentMassSealed CurrentMassBasic
  CurrentOpenRestriction CurrentOpenRestrictionSupport
  CurrentOpenRestrictionBoundary CurrentOpenRestrictionMass
  CurrentLipschitzCompactImage FlatCurrentsUP FlatCurrentFinite
  CurrentFlatOpenRestriction CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzSupportAgreement CurrentOpenIdentitySmooth
  CurrentCompactMapProper CurrentCompactPushforwardAlgebra
  CurrentFlatSmoothPushforward CurrentCompactTubeIndex
  CurrentCompactClosedTubeInside RectifiableCurrentApproximationUP
  IntegralCurrentClassesUP RectifiableCurrentBasic IntegralCurrentInclusions
  IntegralCurrentMonotone RectifiableCurrentOpenNeighbourhood
  LipschitzNeighbourhoodRetractUP LipschitzNeighbourhoodRetractBasic
  AdditiveSubgroupRepresentationUP IntegralCurrentGroupSpaces
  FlatChainsModNuFactor FlatChainsModNuSize FlatChainsModNuGroup
  FlatChainsModNuPushforward FlatChainsModNuCongruence
  FlatChainsModNuLocalisation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuFlatOpenTransfer.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Variables U W:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Hypothesis hW:forall x,W x->norm_domain_interior NX W x.
Hypothesis hWU:forall x,W x->U x.
Variable J:smooth_compact_set hNX U.
Hypothesis hJW:smooth_compact_carrier J `<=` W.
Variable nu:nat.
Local Notation JW:=(@current_compact_index_in_open R n U W J hJW).
Local Notation res d:=(@current_open_restriction R h2 n d W U hW hU hWU).
Local Notation CU d:=(@current_space R h2 n U hU d).

(** Source for [nu_flat_size_open_transfer]: supporting lemma for "In
    case K is a Lipschitz neighborhood retract, the map represented by
    the lower horizontal arrow is a monomorphism", Federer 4.2.26,
    p. 425: restricting T = A + dS + nu Q, with A, S, Q supported in a
    compact J c W, to the open set W gives a decomposition of
    T restricted W in W (4.1.28, as in 4.1.29, p. 386) with no larger
    masses; hence F^nu_J(T restricted W) <= F^nu_J(T). *)
Lemma nu_flat_size_open_transfer m (T:CU m):
  (@nu_flat_size R h2 n W hW JW nu m (res m T)<=
    @nu_flat_size R h2 n U hU J nu m T)%E.
Proof.
apply: le_ereal_inf_tmp=> _ [A [S [[hA [hS [Q [hQ eT]]]] ->]]].
have hD2 d (Y Z:CU d):res d (Y+Z)=res d Y+res d Z.
  exact: (Bilinear.linD (hom_linear _)).
have hMn d (Y:CU d) k:res d (Y*+k)=res d Y*+k.
  by rewrite -!scaler_nat (Bilinear.linZ (hom_linear _)).
have hRW d (Y:CU d):
    @is_rectifiable_current_supported_in R h2 n d U hU J Y->
    @is_rectifiable_current_supported_in R h2 n d W hW JW (res d Y).
  exact: (@rectifiable_current_open_neighbourhood R h2 n d U W hU hW hWU J
    hJW Y).
have hD:@nu_flat_decomposition R h2 n W hW JW nu m (res m T) (res m A)
    (res m.+1 S).
  split; first exact: hRW.
  split; first exact: hRW.
  exists (res m Q); split.
    have [Q1 [Q2 [hQ1 [hQ2 eQ]]]]:=hQ.
    exists (res m Q1), (res m.+1 Q2); split; first exact: hRW.
    split; first exact: hRW.
    by rewrite eQ hD2 current_open_restriction_boundary.
  by rewrite eT !hD2 hMn current_open_restriction_boundary.
apply: le_trans (@nu_flat_size_lower R h2 n W hW JW nu m _ _ _ hD) _.
exact: leeD
  (@current_open_restriction_mass_bound R h2 n m W U hW hU hWU A)
  (@current_open_restriction_mass_bound R h2 n m.+1 W U hW hU hWU S).
Qed.
End NuFlatOpenTransfer.

Section NuFlatRetract.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable nu:nat.
Local Notation Index:=(smooth_compact_set hNX U).
Local Notation C d:=(@current_space R h2 n U hU d).
Local Notation spt d T:=(@current_support R h2 n U hU d T).
Local Notation IFIn E d T:=
  (@is_integral_flat_current_supported_in R h2 n U hU d E T).
Local Notation Fnu E d T:=(@nu_flat_size R h2 n U hU E nu d T).
Local Notation tube A r:=(@euclidean_closed_support_tube R n A r).

(** Source for [nu_flat_retract_null]: supporting lemma for "In case K
    is a Lipschitz neighborhood retract, the map represented by the
    lower horizontal arrow is a monomorphism", Federer 4.2.26, p. 425:
    if K is a Lipschitz neighbourhood retract (4.1.29, p. 386),
    T in F_(m,K)(U) and F^nu_E(T) = 0 for some compact E, then
    F^nu_K(T) = 0.  The proof uses the localisation bound of p. 424,
    the transfer to the domain W of the retraction r and the
    pushforward bound of p. 424 for r. *)
Lemma nu_flat_retract_null (K E:Index) m (T:C m):
  @is_metric_lipschitz_neighbourhood_retract R XT U
    (smooth_compact_carrier K)->
  IFIn K m T->Fnu E m T=0->Fnu K m T=0.
Proof.
move=> hRetract hT hE0.
have [W [r [hG hLip]]]:=hRetract.
pose hWU:=@metric_neighbourhood_retraction_in_ambient R XT U _ W r hG.
pose hKW:=@metric_neighbourhood_retraction_contains R XT U _ W r hG.
pose hRange:=@metric_neighbourhood_retraction_range R XT U _ W r hG.
pose hFixed:=@metric_neighbourhood_retraction_fixed R XT U _ W r hG.
have hUOpen:@open XT U.
  rewrite openE=> x hx.
  exact: (@norm_domain_interior_neighbourhood R X NX hNX U x).1 (@hU x hx).
have hWOpen:@open XT W.
  have [O [hO ->]]:=@metric_neighbourhood_retraction_relative_open R XT U _
    W r hG.
  exact: openI hUOpen hO.
have hW:forall x,W x->norm_domain_interior NX W x.
  move=> x hx; apply: (@norm_domain_interior_neighbourhood R X NX hNX W x).2.
  exact: open_nbhs_nbhs (conj hWOpen hx).
pose KW:=@current_compact_index_in_open R n U W K hKW.
have [delta [hd hTubeW]]:=@current_compact_closed_tube_inside_exists R n W
  hW KW.
have hTubeU:tube (smooth_compact_carrier K) delta `<=` U.
  by move=> x hx; apply: hWU; exact: hTubeW x hx.
pose J:=@current_compact_closed_tube_index R n U K delta hTubeU.
have hJW:smooth_compact_carrier J `<=` W:=hTubeW.
have hKJ:forall x,smooth_compact_carrier K x->
    norm_domain_interior NX (smooth_compact_carrier J) x.
  move=> x hx; exists delta; split=> // h hh.
  change (tube (smooth_compact_carrier K) delta (x+h)).
  rewrite /euclidean_closed_support_tube.
  by apply/vector_set_sum_membership; exists x, h; split=> //; split=> //;
    rewrite /= ltW.
have hDist:forall x y,U x->~smooth_compact_carrier J x->
    smooth_compact_carrier K y->delta<=NX (x-y).
  move=> x y _ hx hy; rewrite leNgt; apply/negP=> hlt; apply: hx.
  change (tube (smooth_compact_carrier K) delta x).
  rewrite /euclidean_closed_support_tube.
  apply/vector_set_sum_membership; exists y, (x-y); split=> //.
  by split; [rewrite /= ltW|rewrite addrC subrK].
have hKJsub:smooth_compact_carrier K `<=` smooth_compact_carrier J.
  by move=> x hx; exact: (norm_domain_interior_member hNX (hKJ x hx)).
have hsptK:spt m T `<=` smooth_compact_carrier K.
  exact: flat_current_supported_support
    (integral_flat_current_is_flat_supported hT).
(* F^nu_J(T) = 0 by the localisation bound *)
pose KE:=smooth_compact_union K E.
have hKKE:smooth_compact_carrier K `<=` smooth_compact_carrier KE.
  by move=> x hx; left.
have hTKE:IFIn KE m T:=
  @integral_flat_current_compact_monotone R h2 n U hU K KE hKKE m T hT.
have hKE0:Fnu KE m T=0.
  apply/eqP; rewrite eq_le (@nu_flat_size_nonnegative R h2 n U hU KE nu m T).
  rewrite andbT -hE0; apply: (@nu_flat_size_mono R h2 n U hU nu E KE m T).
  by move=> x hx; right.
have hJ0:Fnu J m T=0.
  have hb:=@federer_4_2_26_localisation_bound R h2 n U hU nu K J KE m T
    delta hTKE hsptK hKJ hd hDist.
  rewrite hKE0 mule0 in hb.
  by apply/eqP; rewrite eq_le hb (@nu_flat_size_nonnegative R h2 n U hU J nu).
(* restriction to W *)
have hTJ:IFIn J m T:=
  @integral_flat_current_compact_monotone R h2 n U hU K J hKJsub m T hT.
pose JW:=@current_compact_index_in_open R n U W J hJW.
pose S:=@current_open_restriction R h2 n m W U hW hU hWU T.
have hSIF:@is_integral_flat_current_supported_in R h2 n W hW m JW S.
  have [A [S0 [hA [hS0 eT]]]]:=hTJ.
  exists (@current_open_restriction R h2 n m W U hW hU hWU A),
    (@current_open_restriction R h2 n m.+1 W U hW hU hWU S0).
  split; first exact: (@rectifiable_current_open_neighbourhood R h2 n m U W
    hU hW hWU J hJW A hA).
  split; first exact: (@rectifiable_current_open_neighbourhood R h2 n m.+1 U
    W hU hW hWU J hJW S0 hS0).
  rewrite /S eT (Bilinear.linD (hom_linear _)).
  by rewrite current_open_restriction_boundary.
have hSW0:@nu_flat_size R h2 n W hW JW nu m S=0.
  apply/eqP; rewrite eq_le (@nu_flat_size_nonnegative R h2 n W hW JW nu m S).
  by rewrite andbT -hJ0; exact: nu_flat_size_open_transfer.
have hSFlat:=@integral_flat_current_is_flat_supported R h2 n W hW JW m S hSIF.
have hSGlobal:@is_flat_current R h2 n m W hW S by exists JW.
have hSCompact:=@flat_supported_current_compact R h2 n m W hW JW S hSFlat.
(* the pushforward by r *)
pose hImage:=fun x (hx:W x)=>smooth_compact_in_domain K (r x) (hRange x hx).
pose hLocal:=@metric_lipschitz_is_local R XT XT W r hLip.
have hLipJ:@is_metric_lipschitz R XT XT (smooth_compact_carrier JW) r.
  have [M0 [hM0 hB]]:=hLip; exists M0; split=> //.
  apply: (@metric_lipschitz_bound_restrict R XT XT W _ r M0 _ hB).
  by move=> x hx; exact: hJW x hx.
pose P:=@CurrentFlatLipschitzPushforward.value R h2 n n m W U hW hU r hImage
  hLocal S hSGlobal.
have hPB:=@federer_4_2_26_pushforward_bound R h2 n n W U hW hU r hImage
  hLocal JW nu m S hSGlobal _ hSIF (metric_lipschitz_constant_specification
    hLipJ).
rewrite hSW0 mule0 in hPB.
(* r_#(T restricted W) = T, as in 4.1.29 *)
have hAgree:forall x,@current_support R h2 n W hW m S x->r x=x.
  move=> x hx; apply: hFixed; apply: hsptK.
  exact: (@current_open_restriction_support_subset R h2 n m W U hW hU hWU T
    x hx).
pose hId:=@current_open_identity_smooth R n W hW.
pose hIdLocal:=@norm_class_one_locally_metric_lipschitz R X X NX NX hNX hNX
  W (fun x:X=>x)
  ((@norm_class_firstP R X X NX NX hNX hNX W (fun x:X=>x)).1 (hId 1%N)).
have hSame:=@current_flat_lipschitz_support_agreement R h2 n n m W U hW hU
  r (fun x:X=>x) hImage hWU hLocal hIdLocal S hSGlobal hAgree.
pose hIdProper:=@current_compact_map_proper R h2 n n m W U hW S
  (fun x:X=>x) hWU (norm_class_continuous (hId 0%N)) hSCompact.
have hSmooth:=@current_flat_lipschitz_pushforward_smooth R h2 n n m W U hW hU
  (fun x:X=>x) hWU hIdLocal S hSGlobal hId hIdProper.
have hTFlat:=@integral_flat_current_is_flat_supported R h2 n U hU J m T hTJ.
have hRecover:=@flat_current_neighbourhood_inclusion_recovery R h2 n m
  U W hU hW hWU J hJW T hTFlat hSCompact.
have hPT:P=T:=eq_trans hSame (eq_trans hSmooth hRecover).
rewrite -/P hPT in hPB.
(* conclusion: r(J) c K *)
apply/eqP; rewrite eq_le (@nu_flat_size_nonnegative R h2 n U hU K nu m T).
rewrite andbT; apply: le_trans hPB.
apply: (@nu_flat_size_mono R h2 n U hU nu _ K m T).
rewrite current_lipschitz_compact_image_carrier=> x [y hy <-].
exact: hRange y (smooth_compact_in_domain JW y hy).
Qed.

(** Source for [federer_4_2_26_retract_monomorphism]: Federer 4.2.26,
    p. 425, "In case K is a Lipschitz neighborhood retract, the map
    represented by the lower horizontal arrow is a monomorphism".
    Direct formalisation: the lower arrow F^nu_(m,K)(U) -> F^nu_m(U)
    of [federer_4_2_26_diagram] is injective.  The remark "it is not
    known whether this is true for all K" is not an assertion. *)
Theorem federer_4_2_26_retract_monomorphism (K:Index) m:
  @is_metric_lipschitz_neighbourhood_retract R XT U
    (smooth_compact_carrier K)->
  injective (@nu_flat_factor_inclusion R h2 n U hU nu K m).
Proof.
move=> hRet p q e.
pose hs:=@nu_flat_group_size_is_pseudo_size R h2 n U hU K nu m.
have [zp ep]:exists z,p=@nu_flat_coset R h2 n U hU K nu m z.
  by exists (repr p); rewrite /nu_flat_coset pseudo_size_class_repr.
have [zq eq]:exists z,q=@nu_flat_coset R h2 n U hU K nu m z.
  by exists (repr q); rewrite /nu_flat_coset pseudo_size_class_repr.
have hD:=(@federer_4_2_26_diagram R h2 n U hU nu K m).2.1.
move: e; rewrite ep eq !hD.
move/(@federer_4_2_26_chain_class_eq R h2 n U hU nu m)=> [E hE].
rewrite !(@nu_flat_inclusion_carrierE R h2 n U hU K m) in hE.
apply/(@federer_4_2_26_factor_coset_eq R h2 n U hU K nu m).
apply: (nu_flat_retract_null hRet _ hE).
rewrite -raddfB.
exact: (additive_subgroup_representation_member
  (@integral_flat_current_group_laws R h2 n m U hU K) (zp-zq)).
Qed.

End NuFlatRetract.
