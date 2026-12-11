(** Federer (1969), 4.1.15, p. 372, 4.2.15, p. 413, and
    4.2.26, p. 425. A chart map that fixes the modular
    support fixes the congruence class of an integral flat
    current. The smooth comparison agrees on neighbourhoods
    where actual representatives can be used. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  NormBoundedLinearTopology
  FiniteCoordinates HilbertFormCompactness SmoothCompactSet
  SmoothCompactNeighbourhoods CurrentSpaces CurrentSupportGeometry
  FlatCurrentsUP IntegralCurrentClassesUP IntegralCurrentInclusions
  IntegralCurrentAlgebra IntegralCurrentMonotone LipschitzUP LipschitzBasic
  CurrentLipschitzCompactImage CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzSupportAgreement FlatCompactnessRetraction
  FlatChainsModNuCongruence FlatChainsModNuSize FlatChainsModNuMass
  FlatChainsModNuPushforward FlatChainsModNuRepresentative
  FlatChainsModNuInterior FlatChainsModNuRetract RadialSmoothingFamilies
  AdmissibleDeformationPushforward BoundaryRectifiabilityLocalReplacement
  BoundaryRectifiabilityApproximation IntegralClosureBall
  NuBoundaryChartPush NuBoundaryChartModularLimitAll.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuBoundaryChartFixedAll.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation Flat := (@is_flat_current R h2 n m Full hFull).
Local Notation GIF := (@is_integral_flat_current R h2 n Full hFull m).
Local Notation IF K :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull m K).
Local Notation Cong := (@nu_congruent R h2 n Full hFull nu m).
Local Notation Fnu K := (@nu_flat_size R h2 n Full hFull K nu m).
Local Notation car := smooth_compact_carrier.
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation Snu := (@nu_support R h2 n Full hFull nu m).
Local Notation Loc f := (@is_locally_metric_lipschitz R XT XT Full f).
Local Notation Bound f L := (@is_metric_lipschitz_bound R XT XT Full f L).
Local Notation img := (fun (_ : X) (_ : True) => Logic.I).
Local Notation Push f hF := (@CurrentFlatLipschitzPushforward.value R h2 n n m
  Full Full hFull hFull f img hF).

(** Source for [nu_boundary_chart_push_fixed_index_all_degrees]: the compact
    Lipschitz image law of Federer 4.2.26, p. 424, with the
    image index enlarged to a common compact for the two
    families used on p. 372. *)
Local Lemma nu_boundary_chart_push_fixed_index_all_degrees (K D : Index)
    (f : X -> X) (hF : Loc f) (W : C) (hW : Flat W) :
  IF K W -> (forall x, car K x -> car D (f x)) ->
  IF D (Push f hF W hW).
Proof.
move=> hWK hD.
pose J := @current_lipschitz_compact_image R n n Full Full hFull f img hF K.
have hJD : car J `<=` car D.
  rewrite current_lipschitz_compact_image_carrier.
  by move=> y [x hx <-]; exact: hD.
apply: (@integral_flat_current_compact_monotone R h2 n Full hFull
  J D hJD m).
exact: (@nu_flat_push_integral_flat R h2 n n Full Full hFull hFull
  f img hF K m W hW hWK).
Qed.

(** Source for [nu_boundary_chart_modular_support_agreement_all]: the
    fixed-support comparison on p. 413 of Federer 4.2.15 in the
    modular setting. Use the paired smoothings of 4.1.15,
    p. 372, and a representative from p. 425 of 4.2.26 inside
    each neighbourhood where the two maps agree. *)
Theorem nu_boundary_chart_modular_support_agreement_all (f : X -> X)
    (hF : Loc f) (W : C) (hWF : Flat W) :
  @is_metric_lipschitz R XT XT Full f -> GIF W ->
  (forall x, Snu W x -> f x = x) -> Cong (Push f hF W hWF) W.
Proof.
move=> [L [hL hLip]] hWI hFix.
have [J hJ] := hWI.
have [K hJK] := @smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) Full hFull J.
have hJinK x (hx : car J x) : car K x :=
  norm_domain_interior_member hNX (hJK x hx).
have hWK := @integral_flat_current_compact_monotone R h2 n Full hFull
  J K hJinK m W hJ.
have hWIn x (hx : spt W x) : norm_domain_interior NX (car K) x.
  exact: (hJK x (@nu_flat_support_in R h2 n Full hFull J m W hJ x hx)).
pose g (x : X) := x.
have hG : Bound g 1.
  by split; [exact: ler01|move=> x y _ _; rewrite mul1r].
pose hGLocal := metric_lipschitz_is_local (metric_lipschitz_of_bound hG).
pose l := 2 * L + 1.
have hl : 1 <= l by rewrite /l; lra.
have hLl : L <= l by rewrite /l; lra.
have hLf : Bound f l := metric_lipschitz_bound_increase hLip hLl.
have hLg : Bound g l := metric_lipschitz_bound_increase hG hl.
have [a [b [hAS [hBS [hAL [hBL [hAU [hBU hSame]]]]]]]] :=
  @radial_smoothing_families_exists R n n f g L 1 (ltW hL) ler01
    (fun x y => hLip.2 x y Logic.I Logic.I)
    (fun x y => hG.2 x y Logic.I Logic.I).
have [N1 hN1] := hAU 1 ltr01.
have [N2 hN2] := hBU 1 ltr01.
pose N0 := maxn N1 N2.
pose a' i := a (N0 + i)%N.
pose b' i := b (N0 + i)%N.
have hA i : Bound (a' i) l.
  apply: (@metric_lipschitz_bound_increase R XT XT Full (a' i) L l _ hLl).
  split; first exact: ltW hL.
  move=> x y _ _; exact: hAL.
have hB i : Bound (b' i) l.
  by split; [exact: le_trans ler01 hl|move=> x y _ _; exact: hBL].
pose hALocal i := metric_lipschitz_is_local (metric_lipschitz_of_bound (hA i)).
pose hBLocal i := metric_lipschitz_is_local (metric_lipschitz_of_bound (hB i)).
pose KF := @current_lipschitz_compact_image R n n Full Full hFull f img hF K.
have [cF hCF] := @admissible_compact_norm_bound R n (car KF)
  (smooth_compact_is_compact KF).
have [cK hCK] := @admissible_compact_norm_bound R n (car K)
  (smooth_compact_is_compact K).
pose r := Num.max 0 (Num.max cF cK) + 2.
pose D := @closed_ball_index R n 0 r.
have hr : 0 < r.
  have h0 : (0 : R) <= Num.max 0 (Num.max cF cK) by rewrite le_max lexx.
  by rewrite /r; lra.
have hDF x : car K x -> NX (f x) + 1 <= r.
  move=> hx.
  have hf : car KF (f x) by rewrite current_lipschitz_compact_image_carrier;
    exists x.
  have hF0 : cF <= Num.max 0 (Num.max cF cK) by rewrite !le_max lexx !orbT.
  have := hCF _ hf; by rewrite /r; lra.
have hDG x : car K x -> NX (g x) + 1 <= r.
  move=> hx.
  have hG0 : cK <= Num.max 0 (Num.max cF cK) by rewrite !le_max lexx !orbT.
  have := hCK _ hx; by rewrite /r /g; lra.
have hAI i x : car K x -> car D (a' i x).
  move=> hx; change (NX (a' i x - 0) <= r); rewrite subr0.
  have h := hN1 (N0 + i)%N (leq_trans (leq_maxl N1 N2) (leq_addr i N0)) x.
  have hTri := @real_seminorm_triangle R X NX hNX.1 (a' i x - f x) (f x).
  rewrite subrK in hTri.
  have hCeil : 1 + NX (f x) <= r by rewrite addrC; exact: hDF x hx.
  exact: le_trans hTri (le_trans (lerD (ltW h) (lexx _)) hCeil).
have hBI i x : car K x -> car D (b' i x).
  move=> hx; change (NX (b' i x - 0) <= r); rewrite subr0.
  have h := hN2 (N0 + i)%N (leq_trans (leq_maxr N1 N2) (leq_addr i N0)) x.
  have hTri := @real_seminorm_triangle R X NX hNX.1 (b' i x - g x) (g x).
  rewrite subrK in hTri.
  have hCeil : 1 + NX (g x) <= r by rewrite addrC; exact: hDG x hx.
  exact: le_trans hTri (le_trans (lerD (ltW h) (lexx _)) hCeil).
have hFIn x hx := @closed_ball_index_interior R n (f x) r (hDF x hx).
have hGIn x hx := @closed_ball_index_interior R n (g x) r (hDG x hx).
have hRet := @integral_closure_ball_retract R n 0 r (ltW hr).
have hAF (e : R) (he : 0 < e) : exists N, forall i, (N <= i)%N ->
    forall x, car K x -> NX (a' i x - f x) < e.
  have [N hN] := hAU e he; exists N=> i hi x _.
  exact: hN (N0 + i)%N (leq_trans hi (leq_addl N0 i)) x.
have hBG (e : R) (he : 0 < e) : exists N, forall i, (N <= i)%N ->
    forall x, car K x -> NX (b' i x - g x) < e.
  have [N hN] := hBU e he; exists N=> i hi x _.
  exact: hN (N0 + i)%N (leq_trans hi (leq_addl N0 i)) x.
have hLa := @nu_boundary_chart_smooth_modular_limit_all R h2 n nu m K D
  f hF a' l hALocal W hWF hWK hWIn hRet hl hLf
  (fun i => hAS (N0 + i)%N) hA hAI hFIn hAF.
have hLb := @nu_boundary_chart_smooth_modular_limit_all R h2 n nu m K D
  g hGLocal b' l hBLocal W hWF hWK hWIn hRet hl hLg
  (fun i => hBS (N0 + i)%N) hB hBI hGIn hBG.
have eW := @flat_compactness_push_fixed R h2 n g hGLocal m W hWF
  (fun _ _ => erefl).
rewrite (@flat_compactness_push_value R h2 n g hGLocal m W hWF) in eW.
rewrite eW in hLb.
have hZero i : (Fnu D (Push (a' i) (hALocal i) W hWF -
    Push (b' i) (hBLocal i) W hWF) = 0%E).
  have [O [hOpen [hSO hO]]] := hSame (Snu W) hFix (N0 + i)%N.
  have hInt x (hx : Snu W x) : norm_domain_interior NX O x.
    exact: (@norm_domain_interior_neighbourhood R X NX hNX O x).2
      (open_nbhs_nbhs (conj hOpen (hSO x hx))).
  have [V [hVI [hCong hV]]] := @federer_4_2_26_neighbourhood_representative
    R h2 n Full hFull nu m W O hWI hInt.
  have hVF : Flat V by have [E hE] := hVI; exact: nu_flat_if_flat hE.
  have hC1 := @nu_boundary_chart_push_congruent R h2 n n nu
    (a' i) (hALocal i) m W V hWF hVF hWI hVI hCong.
  have hC2 := @nu_boundary_chart_push_congruent R h2 n n nu
    (b' i) (hBLocal i) m W V hWF hVF hWI hVI hCong.
  have eV := @current_flat_lipschitz_support_agreement R h2 n n m
    Full Full hFull hFull (a' i) (b' i) img img (hALocal i) (hBLocal i)
    V hVF (fun x hx => hO x (hV x hx)).
  rewrite eV in hC1.
  have hC := nu_congruent_trans hC1 (nu_congruent_sym hC2).
  have hAD := @nu_boundary_chart_push_fixed_index_all_degrees K D (a' i)
    (hALocal i) W hWF hWK (hAI i).
  have hBD := @nu_boundary_chart_push_fixed_index_all_degrees K D (b' i)
    (hBLocal i) W hWF hWK (hBI i).
  have [E hE] := hC.
  exact: (@nu_flat_retract_null R h2 n Full hFull nu D E m _ hRet
    (integral_flat_current_subtract_supported hAD hBD) hE).
exists D; apply/eqP; rewrite eq_le nu_flat_size_nonnegative andbT.
apply/lee_addgt0Pr=> e he; rewrite add0e.
have he2 : 0 < e / 2 by rewrite divr_gt0.
have [M1 hM1] := hLa (e / 2) he2.
have [M2 hM2] := hLb (e / 2) he2.
pose i := maxn M1 M2.
pose A := Push f hF W hWF.
pose B := Push (a' i) (hALocal i) W hWF.
pose C0 := Push (b' i) (hBLocal i) W hWF.
have hAB := hM1 i (leq_maxl _ _).
have hCW := hM2 i (leq_maxr _ _).
have -> : A - W = (A - B) + (B - C0) + -(W - C0).
  by rewrite [A - B + _]addrA subrK opprB addrA subrK.
apply: le_trans (@nu_flat_size_add_any R h2 n Full hFull nu D m _ _) _.
rewrite nu_flat_size_opp.
apply: le_trans (leeD (@nu_flat_size_add_any R h2 n Full hFull nu D m _ _)
  (lexx _)) _.
rewrite -/B -/C0 (hZero i) adde0.
rewrite (splitr e) EFinD.
exact: leeD (ltW hAB) (ltW hCW).
Qed.
End NuBoundaryChartFixedAll.
