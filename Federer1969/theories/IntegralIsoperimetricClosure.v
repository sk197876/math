(** Federer (1969), 4.2.10, p. 408: the two corollaries of the
    deformation theorem stated after the isoperimetric inequality.
    "A rather trivial corollary of 4.2.9 is the proposition that R_m(R^m)
    equals the M closure of P_m(R^m); clearly R_m(R^m) equals the M
    closure of I_m(R^m), and applying the theorem with T in I_m(R^m) we
    obtain S = 0, M(T - P) = M(Q) <= eps gamma M(boundary T). ...
    Recalling 4.1.15 we find that every m dimensional rectifiable current
    in R^n, whose support is contained in some m dimensional affine
    subspace of R^n, belongs to the M closure of P_m(R^n)."
    Here P_m denotes the integral polyhedral chains; all m >= 0 are
    covered (for m = 0, 4.2.9(3) gives Q = 0, so T = P).
    Divergence: the M closure of P_m(R^m) in the space of all currents
    also contains currents with noncompact support (for instance the mass
    limit of the sums of the cubes of side 2^(-i) centred at 3 i e_1),
    which do not belong to R_m(R^m).  The first corollary is therefore
    formalised with a common bound for the supports of the approximating
    chains ([federer_4_2_10_rectifiable_closure]); its density half,
    [isoperimetric_rectifiable_polyhedral_density], needs no such bound
    and keeps the chains near the given compact set.  The second
    corollary is [federer_4_2_10_affine_plane_closure]. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity InnerNorm HilbertFormCompactness
  InnerMetric GrassmannAbbreviations EuclideanInnerProduct AffineMaps
  LipschitzUP SmoothCompactSet CurrentDomain CurrentSpaces CurrentBoundary
  CurrentAboveDimension CurrentMassSealed CurrentMassBasic
  CurrentMassFiniteAlgebra CurrentFiniteMassTriangle FlatCurrentsUP
  NormalCurrentsUP NormalCurrentBoundary IntegralCurrentClassesUP
  IntegralCurrentUnionInclusions PolyhedralCurrentUnion
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  RectifiableCurrentMassClosed RectifiableImageIntegral
  RectifiableCurrentPushforward AdmissibleDeformationRectifiableIndex
  VectorSetSum VectorSetSumLaws EuclideanClosedSupportTube
  ProjectedThickeningBounds BoundaryRectifiabilityLocalReplacement
  BoundaryRectifiabilityApproximation CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic CurrentFlatLipschitzComposition
  CurrentFlatIdentityPushforward CurrentFlatLipschitzSupportAgreement
  CurrentFlatSmoothPushforward CurrentNormalLipschitzMassBound
  CurrentCompactPushforwardAlgebra CurrentCompactMapProper
  CurrentLipschitzCompactImage FlatCurrentUnion EuclideanAffineSmooth
  PolyhedralAffineImages AffineSubspaceSpace AffinePlaneNonexpandingSection
  FlatBoxRigidityBox DeformationTheoremStatement DeformationTheoremMain
  DeformationTheorem.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ClosureTube.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation tube := (@euclidean_closed_support_tube R n).

(** Source for [isoperimetric_tube_monotone]: supporting lemma; the closed
    tubes {a + v : a in A, |v| <= r} increase with A and r; used for the
    supports in the corollaries of Federer 4.2.10, p. 408 (4.2.9(4),
    p. 406). *)
Lemma isoperimetric_tube_monotone (A B : set X) (r s : R) :
  A `<=` B -> r <= s -> tube A r `<=` tube B s.
Proof.
move=> hAB hrs; rewrite /euclidean_closed_support_tube.
apply: vector_set_sum_monotone=> // v hv.
exact: le_trans hv hrs.
Qed.

(** Source for [isoperimetric_tube_norm_bound]: supporting lemma; if
    |a| <= c for a in A, then |x| <= c + r on the closed tube of radius r
    around A; used for the bounded supports in the corollary of Federer
    4.2.10, p. 408. *)
Lemma isoperimetric_tube_norm_bound (A : set X) (c r : R) :
  (forall a, A a -> NX a <= c) ->
  forall x, tube A r x -> NX x <= c + r.
Proof.
move=> hA x; rewrite /euclidean_closed_support_tube.
move=> /vector_set_sum_membership [a [v [ha [hv ->]]]].
apply: le_trans (real_seminorm_triangle hNX.1 a v) _.
exact: lerD (hA a ha) hv.
Qed.
(** Source for [isoperimetric_tube_superset]: supporting lemma; a set is
    contained in its closed tube of radius r >= 0, a = a + 0 with
    |0| = 0 <= r; used for the case m = 0 of the corollaries of Federer
    4.2.10, p. 408. *)
Lemma isoperimetric_tube_superset (A : set X) (r : R) :
  0 <= r -> A `<=` tube A r.
Proof.
move=> hr a ha; rewrite /euclidean_closed_support_tube -[a]addr0.
apply: vector_set_sum_contains=> //.
by rewrite /= (real_seminorm_zero hNX.1).
Qed.
End ClosureTube.

Section ClosurePositive.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variable j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation FullX := (fun _ : X => True).
Local Notation hFullX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C k := (@current_space R h2 m FullX hFullX k).
Local Notation spt k := (@current_support R h2 m FullX hFullX k).
Local Notation M k := (@CurrentMass.value R h2 m k FullX hFullX).
Local Notation tube := (@euclidean_closed_support_tube R m).

(** Source for [isoperimetric_integral_polyhedral_density_positive]:
    Federer 4.2.10, p. 408, "applying the theorem with T in I_m(R^m) we
    obtain S = 0, M(T - P) = M(Q) <= eps gamma M(boundary T)", for m > 0:
    every T in I_m(R^m) is the mass limit of integral polyhedral chains P,
    which may be chosen with spt P within distance eta of spt T
    (4.2.9(4), p. 406). *)
Lemma isoperimetric_integral_polyhedral_density_positive
    (T : C m) (delta eta : R) :
  is_integral_current T -> 0 < delta -> 0 < eta ->
  exists P : C m, [/\ is_integral_polyhedral_current P,
    spt m P `<=` tube (spt m T) eta & (M m (T - P) < delta%:E)%E].
Proof.
move=> hI hdelta heta.
have hN := integral_current_is_normal hI.
have [d [hd0 hBd]] := current_finite_mass_value
  (normal_current_is_flat_finite_mass (normal_current_boundary hN)).2.
have [g [hg0 hgE]] : exists g : R,
    0 <= g /\ @deformation_theorem_constant R m m = g.
  exists (@deformation_theorem_constant R m m); split=> //.
  by rewrite /deformation_theorem_constant mulr_ge0 ?exprn_ge0 ?ler0n.
have hm0 : 0 < (2 * m%:R : R) by rewrite mulr_gt0 ?ltr0n.
have hw0 : 0 < g * d + 1.
  apply: ltr_wpDl; last exact: ltr01.
  exact: mulr_ge0.
have [eps [heps hepsE hepsD]] : exists eps : R,
    [/\ 0 < eps, 2 * m%:R * eps <= eta & eps * (g * d + 1) <= delta].
  exists (Num.min (eta / (2 * m%:R)) (delta / (g * d + 1))).
  split; first by rewrite lt_min !divr_gt0.
    by rewrite mulrC -ler_pdivlMr // ge_min lexx.
  by rewrite -ler_pdivlMr // ge_min lexx orbT.
have [P [Q [S hC]]] := @federer_4_2_9_main R h2 m m hFullX T eps hN heps.
case: hC=> [[hPN hQN _] hdec [_ _ hmQ _] [hsup _] _ hint _].
have [hPI _ _] := hint hI.
have hS0 : S = 0 := current_above_dimension (ltnSn m) S.
exists P; split=> //.
  move=> x hx.
  exact: (isoperimetric_tube_monotone (@subset_refl _ _) hepsE)
    _ (hsup x (or_introl hx)).
have -> : T - P = Q by rewrite hdec hS0 raddf0 addr0 [P + Q]addrC addrK.
have [q [hq0 hQq]] :=
  current_finite_mass_value (normal_current_is_flat_finite_mass hQN).2.
rewrite hQq hBd hgE -!EFinM lee_fin in hmQ.
have hxj : 0 < eps ^+ j by rewrite exprn_gt0.
have hxS : 0 < eps ^+ j.+1 by rewrite exprn_gt0.
have hq : q <= g * d * eps.
  rewrite ler_pdivrMr // in hmQ.
  apply: le_trans hmQ _; rewrite exprS le_eqVlt; apply/orP; left.
  apply/eqP; field; rewrite ?expf_neq0 //; exact: lt0r_neq0.
rewrite hQq lte_fin.
by clear -hq hepsD heps; nra.
Qed.

End ClosurePositive.

Section ClosureZero.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Local Notation X := (R_n R 0).
Local Notation NX := (inner_norm (@euclidean_inner_productP R 0)).
Local Notation FullX := (fun _ : X => True).
Local Notation hFullX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C k := (@current_space R h2 0 FullX hFullX k).
Local Notation spt k := (@current_support R h2 0 FullX hFullX k).
Local Notation M k := (@CurrentMass.value R h2 0 k FullX hFullX).
Local Notation tube := (@euclidean_closed_support_tube R 0).

(** Source for [isoperimetric_integral_polyhedral_density_zero]: Federer
    4.2.10, p. 408, "applying the theorem with T in I_m(R^m) we obtain
    S = 0", for m = 0: then Q = 0 by 4.2.9(3), p. 406, hence T = P is an
    integral polyhedral chain. *)
Lemma isoperimetric_integral_polyhedral_density_zero (T : C 0) (delta eta : R) :
  is_integral_current T -> 0 < delta -> 0 < eta ->
  exists P : C 0, [/\ is_integral_polyhedral_current P,
    spt 0 P `<=` tube (spt 0 T) eta & (M 0 (T - P) < delta%:E)%E].
Proof.
move=> hI hdelta heta.
have hN := integral_current_is_normal hI.
have [P [Q [S hC]]] := @federer_4_2_9_main R h2 0 0 hFullX T 1 hN ltr01.
case: hC=> _ hdec [_ hQ0 _] _ _ hint.
have [hPI _ _] := hint hI.
have hS0 : S = 0 := current_above_dimension (ltn0Sn 0) S.
have hTP : T = P by rewrite hdec hQ0 hS0 raddf0 !addr0.
exists P; split=> //; rewrite -hTP.
  exact: isoperimetric_tube_superset (ltW heta).
by rewrite subrr current_mass_zero lte_fin.
Qed.
End ClosureZero.

Section ClosureDensity.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Local Notation X p := (R_n R p).
Local Notation NX p := (inner_norm (@euclidean_inner_productP R p)).
Local Notation FullX p := (fun _ : X p => True).
Local Notation hFullX p := (fun (x : X p) (_ : True) =>
  @norm_full_domain_interior R (X p) (NX p) x).
Local Notation C p := (@current_space R h2 p (FullX p) (hFullX p) p).
Local Notation spt p := (@current_support R h2 p (FullX p) (hFullX p) p).
Local Notation M p := (@CurrentMass.value R h2 p p (FullX p) (hFullX p)).
Local Notation tube p := (@euclidean_closed_support_tube R p).
Local Notation hNX p :=
  (inner_norm_real_norm (@euclidean_inner_productP R p)).

(** Source for [isoperimetric_integral_supported_rectifiable]: supporting
    lemma; I_(m,K)(R^m) is contained in R_(m,K)(R^m) by the definition of
    I_(m,K) in Federer 4.1.24, p. 381; used for the supports in the
    corollaries of 4.2.10, p. 408. *)
Lemma isoperimetric_integral_supported_rectifiable (m : nat)
    (K : smooth_compact_set (hNX m) (FullX m)) (T : C m) :
  @is_integral_current_supported_in R h2 m (FullX m) (hFullX m) m K T ->
  @is_rectifiable_current_supported_in R h2 m m (FullX m) (hFullX m) K T.
Proof. by case: m K T=> [|j] K T hT; [exact: hT | exact: hT.1]. Qed.

(** Source for [isoperimetric_integral_polyhedral_density]: Federer
    4.2.10, p. 408, "applying the theorem with T in I_m(R^m) we obtain
    S = 0, M(T - P) = M(Q) <= eps gamma M(boundary T)": I_m(R^m) is
    contained in the M closure of P_m(R^m), for every m, with spt P
    within distance eta of spt T. *)
Lemma isoperimetric_integral_polyhedral_density (m : nat) (T : C m)
    (delta eta : R) :
  is_integral_current T -> 0 < delta -> 0 < eta ->
  exists P : C m, [/\ is_integral_polyhedral_current P,
    spt m P `<=` tube m (spt m T) eta & (M m (T - P) < delta%:E)%E].
Proof.
case: m T=> [|j] T.
  exact: isoperimetric_integral_polyhedral_density_zero.
exact: isoperimetric_integral_polyhedral_density_positive.
Qed.
End ClosureDensity.

Section ClosureTop.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation FullX := (fun _ : X => True).
Local Notation hFullX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C k := (@current_space R h2 m FullX hFullX k).
Local Notation spt k := (@current_support R h2 m FullX hFullX k).
Local Notation M k := (@CurrentMass.value R h2 m k FullX hFullX).
Local Notation tube := (@euclidean_closed_support_tube R m).

(** Source for [isoperimetric_rectifiable_polyhedral_density]: Federer
    4.2.10, p. 408, density half of "R_m(R^m) equals the M closure of
    P_m(R^m)": "clearly R_m(R^m) equals the M closure of I_m(R^m)"
    (4.1.24, p. 382), and every member of I_m(R^m) is a mass limit of
    integral polyhedral chains; for T in R_(m,K)(R^m) the chains may be
    chosen with support within distance eta of K. *)
Lemma isoperimetric_rectifiable_polyhedral_density
    (K : smooth_compact_set hNX FullX) (T : C m) (delta eta : R) :
  @is_rectifiable_current_supported_in R h2 m m FullX hFullX K T ->
  0 < delta -> 0 < eta ->
  exists P : C m, [/\ is_integral_polyhedral_current P,
    spt m P `<=` tube (smooth_compact_carrier K) eta &
    (M m (T - P) < delta%:E)%E].
Proof.
move=> hT hdelta heta.
have hd2 : 0 < delta / 2 by rewrite divr_gt0.
have [Q [hQK hTQ]] := integral_current_mass_dense_in_rectifiable hT hd2.
have hQI : is_integral_current Q by exists K.
have [P [hPI hPS hQP]] :=
  isoperimetric_integral_polyhedral_density hQI hd2 heta.
exists P; split=> //.
  move=> x hx; apply: (isoperimetric_tube_monotone _ (lexx eta)) _ (hPS x hx).
  exact: rectifiable_current_support
    (isoperimetric_integral_supported_rectifiable hQK).
have hTQf : (M m (T - Q) < +oo)%E := lt_trans hTQ (ltry _).
have hQPf : (M m (Q - P) < +oo)%E := lt_trans hQP (ltry _).
have -> : T - P = (T - Q) + (Q - P) by rewrite addrA subrK.
apply: le_lt_trans (current_finite_mass_triangle hTQf hQPf) _.
have -> : delta%:E = (delta / 2)%:E + (delta / 2)%:E.
  by rewrite -EFinD -splitr.
exact: lteD.
Qed.

(** Source for [federer_4_2_10_rectifiable_closure]: Federer 4.2.10,
    p. 408, direct formalisation of "R_m(R^m) equals the M closure of
    P_m(R^m)" for every m >= 0, with the approximating integral polyhedral
    chains supported in a common ball (correction: without this bound the M
    closure contains currents with noncompact support, which are not in
    R_m(R^m)); the converse inclusion uses that R_(m,K)(R^m) is M closed
    (4.1.24, p. 382). *)
Theorem federer_4_2_10_rectifiable_closure (T : C m) :
  @is_rectifiable_current R h2 m FullX hFullX m T <->
  exists c : R, forall delta : R, 0 < delta -> exists P : C m,
    [/\ is_integral_polyhedral_current P,
      (forall x, spt m P x -> NX x <= c) & (M m (T - P) < delta%:E)%E].
Proof.
split=> [[K hK]|[c hc]].
  have [c0 [_ hc0]] := euclidean_compact_inner_norm_bound
    (compact_real_inner (smooth_compact_is_compact K)).
  exists (c0 + 1)=> delta hdelta.
  have [P [hPI hPS hTP]] :=
    isoperimetric_rectifiable_polyhedral_density hK hdelta ltr01.
  exists P; split=> // x hx.
  exact: isoperimetric_tube_norm_bound hc0 _ (hPS x hx).
exists (closed_ball_index 0 (c + 1)).
apply: rectifiable_current_mass_closed=> delta hdelta.
have [P [hPI hPS hTP]] := hc delta hdelta.
exists P; split=> //.
apply: rectifiable_current_interior_index.
  exact: integral_current_is_rectifiable
    (integral_polyhedral_current_is_integral hPI).
move=> x hx; apply: closed_ball_index_interior.
by rewrite lerD2r; exact: hPS.
Qed.
End ClosureTop.

Section ClosurePlane.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variables m n : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation FullX := (fun _ : X => True).
Local Notation hFullX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullY := (fun (y : Y) (_ : True) =>
  @norm_full_domain_interior R Y NY y).
Local Notation CX := (@current_space R h2 n FullX hFullX m).
Local Notation CY := (@current_space R h2 m FullY hFullY m).
Local Notation sptX := (@current_support R h2 n FullX hFullX m).
Local Notation MX := (@CurrentMass.value R h2 n m FullX hFullX).
Local Notation MY := (@CurrentMass.value R h2 m m FullY hFullY).
Local Notation FlatX := (@is_flat_current R h2 n m FullX hFullX).
Local Notation FlatY := (@is_flat_current R h2 m m FullY hFullY).
Local Notation hImX := (fun (x : X) (_ : True) => Logic.I).
Local Notation hImY := (fun (y : Y) (_ : True) => Logic.I).
Local Notation PushXY g hg T hT :=
  (@CurrentFlatLipschitzPushforward.value R h2 n m m FullX FullY hFullX
    hFullY g hImX hg T hT).
Local Notation PushYX f hf T hT :=
  (@CurrentFlatLipschitzPushforward.value R h2 m n m FullY FullX hFullY
    hFullX f hImY hf T hT).

(** Source for [federer_4_2_10_affine_plane_closure]: Federer 4.2.10,
    p. 408, "Recalling 4.1.15 we find that every m dimensional rectifiable
    current in R^n, whose support is contained in some m dimensional
    affine subspace of R^n, belongs to the M closure of P_m(R^n)": with an
    affine isometry f of R^m onto the plane A and an affine left inverse g
    (2.7.16), T = f# g# T, g# T in R_m(R^m) (4.1.14, 4.1.24), P' in
    P_m(R^m) close to g# T, f# P' in P_m(R^n) (4.1.15) and
    M(T - f# P') <= M(g# T - P') (4.1.14, p. 371, Lip(f) = 1). *)
Theorem federer_4_2_10_affine_plane_closure (A : set X) (T : CX) :
  @is_affine_subspace_dim R X m A ->
  @is_rectifiable_current R h2 n FullX hFullX m T -> sptX T `<=` A ->
  forall delta : R, 0 < delta -> exists P : CX,
    is_integral_polyhedral_current P /\ (MX (T - P) < delta%:E)%E.
Proof.
move=> hA [K hK] hTA delta hdelta.
have [f [g [hf [hg [hgf [hfA [hfiso _]]]]]]] :=
  @affine_plane_nonexpanding_section_exists R n m A hA.
have hfL := @flat_box_affine_local R m n f hf.
have hgL := @flat_box_affine_local R n m g hg.
have hT : FlatX T by exists K; exact: rectifiable_current_flat_supported.
pose gT := PushXY g hgL T hT.
pose hgTF := proj1 (@CurrentFlatLipschitzPushforward.laws R h2 n m m FullX
  FullY hFullX hFullY g hImX hgL T hT).
have hgTR : @is_rectifiable_current_supported_in R h2 m m FullY hFullY
    (@current_lipschitz_compact_image R n m FullX FullY hFullX g hImX hgL K)
    gT := @rectifiable_current_lipschitz_pushforward R h2 n m m FullX FullY
      hFullX hFullY g hImX hgL K T hT hK.
have [P' [hP'I _ hgP]] :=
  isoperimetric_rectifiable_polyhedral_density hgTR hdelta ltr01.
have hP'N := integral_current_is_normal
  (integral_polyhedral_current_is_integral hP'I).
have [hP'F _] := normal_current_is_flat_finite_mass hP'N.
pose hSmooth := @euclidean_affine_map_smooth R m n FullY hFullY f hf.
pose hProper := @current_compact_map_proper R h2 m n m FullY FullX hFullY P'
  f hImY (norm_class_continuous (hSmooth 0%N)) hP'N.2.
exists (PushYX f hfL P' hP'F); split.
  rewrite (@current_flat_lipschitz_pushforward_smooth R h2 m n m FullY FullX
    hFullY hFullX f hImY hfL P' hP'F hSmooth hProper).
  exact: (@integral_polyhedral_affine_union R h2 m n m f hf P' hP'N.2 hP'I).
have hDF : FlatY (gT - P').
  have h := flat_current_linear_combination (-1) hP'F hgTF.
  by rewrite scaleN1r addrC in h.
have hTback : PushYX f hfL gT hgTF = T.
  rewrite -(@current_flat_lipschitz_pushforward_composition R h2 n m n m
    FullX FullY FullX hFullX hFullY hFullX g f hImX hImY hgL hfL T hT).
  have hIdLocal := @flat_box_affine_local R n n (fun x => x)
    (linear_affine_map idfun).
  rewrite -[RHS](@current_flat_lipschitz_identity_pushforward R h2 n m FullX
    hFullX hImX hIdLocal T hT).
  apply: current_flat_lipschitz_support_agreement=> x hx.
  have [y hy] := (hfA x).2 (hTA x hx).
  by rewrite -hy hgf.
rewrite -hTback -(@current_flat_lipschitz_pushforward_subtract R h2 m n m
  FullY FullX hFullY hFullX f hImY hfL gT P' hgTF hP'F hDF).
have [K' hK'] := hDF.
have hfin : (MY (gT - P') < +oo)%E := lt_trans hgP (ltry _).
have hImg := (@CurrentFlatLipschitzPushforward.laws R h2 m n m FullY FullX
  hFullY hFullX f hImY hfL (gT - P') hDF).2 K' hK'.
have hLip : @is_metric_lipschitz_bound R YT XT
    (smooth_compact_carrier K') f 1.
  split=> [|x y _ _]; first exact: ler01.
  by rewrite !real_norm_metric_distanceE hfiso mul1r.
apply: le_lt_trans (@current_flat_lipschitz_image_mass_bound R h2 m n m
  FullY FullX hFullY hFullX f hImY hfL K' (gT - P') _ 1 hK' hfin hImg hLip) _.
by rewrite expr1n mul1e.
Qed.
End ClosurePlane.
