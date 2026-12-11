(** Federer (1969), 4.2.23, p. 419: if C c V c R^n, C is compact, V is
    open, X in P_m(R^n) and spt X c C, then
      inf {M(X - dY) + M(Y) : Y in P_(m+1)(R^n), spt Y c V}
    does not exceed F_C(X).  The compact set C of the book is the compact
    index K below, and the compact set K of the second half of the proof
    is D.  The currents are those of the whole space R^n.
    Divergence.  The preliminary estimate G(X) <= gamma F_C(X),
    gamma = 4 n^(2m+4), is proved for n > 0; for n = 0, m = 0 and X <> 0
    it is false (gamma = 0, while G(X) = M(X) since P_1(R^0) = {0}).  The
    lemma itself holds for n = 0, because N_(m+1)(R^0) = {0} gives
    F_C(X) = M(X) >= G(X); this case is treated separately. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology lra ring zify.
From Federer Require Import Hom Bilinear RealNormUP NormMetric
  NormDifferentialUP InnerNorm InnerNormInequalities HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates VectorSetSum
  SmoothCompactSet SmoothCompactInteriorThickening CurrentSpaces
  CurrentBoundary CurrentBoundarySquared CurrentBoundarySupport
  CurrentMassSealed CurrentMassBasic CurrentMassFiniteAlgebra
  CurrentSupportGeometry CurrentSupportLinearUnion CurrentAboveDimension
  CurrentFlatNorm CurrentFlatFiniteArithmetic CurrentFlatBoundary
  FlatCurrentsUP NormalCurrentsUP NormalCurrentLinear NormalCurrentBoundary
  NormalCurrentFlatMinimumPair IntegralCurrentInclusions
  PolyhedralCurrentAlgebra PolyhedralCurrentUnion PolyhedralCurrentBoundary
  PolyhedralNormal PolyhedralApproximationUP PolyhedralApproximationExistence
  EuclideanClosedSupportTube NormalMassPolyhedralInfimum
  NormalMassPolyhedralDeformation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalMassPolyhedralLemma.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Variable hU : forall x : X, Full x -> norm_domain_interior NX Full x.
Local Notation C p := (@current_space R h2 n Full hU p).
Local Notation M p := (@CurrentMass.value R h2 n p Full hU).
Local Notation NM p := (@current_normal_mass R h2 n Full hU p).
Local Notation bd p := (@current_boundary R h2 n p Full hU).
Local Notation spt p := (@current_support R h2 n Full hU p).
Local Notation F p K := (@current_flat_norm R h2 n p Full hU K).
Local Notation normal p := (@is_normal_current R h2 n Full hU p).
Local Notation polyhedral p := (@is_polyhedral_current R h2 n p Full hU).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation tube := (@euclidean_closed_support_tube R n).
Local Notation gam := (polyhedral_filling_constant R n).

(** Source for [compact_open_tube_margin]: Federer 4.2.23, p. 419, "apply
    4.2.9 with T = X - dN and small eps to express X - dN = R_1 + dS_1
    where ... spt R_1 u spt S_1 c V": the compact set C has a closed
    r neighbourhood {x : dist(x, C) <= r} contained in the open set V. *)
Lemma compact_open_tube_margin (W : set X)
    (hW : forall x, W x -> norm_domain_interior NX W x) (A : set X) :
  compact [set x : XT | A x] -> A `<=` W ->
  exists r : R, 0 < r /\ tube A r `<=` W.
Proof.
move=> hA hAW.
pose KA := @Build_smooth_compact_set R X NX hNX W A hAW hA.
have [r [hr [D [_ hD]]]] := @smooth_compact_interior_thickening R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) W hW KA.
exists r; split=> // x /vector_set_sum_membership [a [b [ha [hb ->]]]].
apply: (smooth_compact_in_domain D).
apply: (hD (a + b) a ha).
by rewrite (addrC a b) addrK.
Qed.

(** Source for [polyhedral_filling_small_parameter]: Federer 4.2.23,
    p. 419, "M(R_1) + M(R_2) <= gamma(1 + eps gamma)[F_C(X) + eps N(X)],
    which implies the preliminary estimate": the right side tends to
    gamma F_C(X) as eps tends to 0. *)
Lemma polyhedral_filling_small_parameter (c f v d e0 : R) :
  0 < d -> 0 < e0 -> 0 <= c -> 0 <= f -> 0 <= v ->
  exists e, [/\ 0 < e, e <= e0 & c * (1 + e * c) * (f + e * v) <= c * f + d].
Proof.
move=> hd he0 hc hf hv.
have h1 : 0 <= c * v by apply: mulr_ge0.
have h2' : 0 <= c * c * f by repeat apply: mulr_ge0.
have h3 : 0 <= c * c * v by repeat apply: mulr_ge0.
have hK : 0 < c * v + c * c * f + c * c * v + 1 by lra.
have [e [he hee0 he1 hed]] : exists e, [/\ 0 < e, e <= e0, e <= 1 &
    e <= d / (c * v + c * c * f + c * c * v + 1)].
  exists (Num.min (Num.min e0 1) (d / (c * v + c * c * f + c * c * v + 1))).
  split.
  - by rewrite !lt_min he0 ltr01 divr_gt0.
  - by rewrite !ge_min lexx.
  - by rewrite !ge_min lexx orbT.
  - by rewrite ge_min lexx orbT.
exists e; split=> //.
have hm := ler_wpM2r (ltW hK) hed.
rewrite mulfVK ?gt_eqF // in hm.
have hev : 0 <= e * (c * c * v) by apply: mulr_ge0; [exact: ltW|].
have hq := ler_wpM2r hev he1.
lra.
Qed.

(** Source for [polyhedral_filling_normal_flat]: Federer 4.2.23, p. 419,
    "use 4.1.23 twice to obtain P_1 ..., P_2 ...", applied to
    X - dN and N in N_(m,C)(R^n), N_(m+1,C)(R^n), which are contained in
    F_(m,C)(R^n), F_(m+1,C)(R^n) (4.1.12, p. 367; 4.1.24, p. 381). *)
Lemma polyhedral_filling_normal_flat p (K : Index) (T : C p) :
  normal p T -> spt p T `<=` smooth_compact_carrier K ->
  @is_flat_current_supported_in R h2 n p Full hU K T.
Proof.
move=> hT hTK e he; exists T; split; first by split.
by rewrite subrr current_flat_norm_zero lte_fin.
Qed.

(** Source for [polyhedral_filling_dimension_zero]: Federer 4.2.23,
    p. 419, "If C c V c R^n, C is compact, V is open, X in P_m(R^n) and
    spt X c C, then inf{M(X - dY) + M(Y): Y in P_(m+1)(R^n), spt Y c V}
    does not exceed F_C(X)", in the case n = 0, where
    N_(m+1)(R^0) = {0} and F_C(X) = M(X). *)
Lemma polyhedral_filling_dimension_zero m (K : Index) (V : set X)
    (Z : C m) :
  n = 0%N -> polyhedral m Z -> spt m Z `<=` smooth_compact_carrier K ->
  (polyhedral_filling_infimum V Z <= F m K Z)%E.
Proof.
move=> hn0 hZ hZK.
have hZn : normal m Z := real_polyhedral_union_normal hZ.
have [A [N [[hA hAK] [[hN hNK] [hdec hF]]]]] :=
  @normal_current_flat_minimum_pair R h2 n m Full hU K Z (conj hZn hZK).
have hlt : (n < m.+1)%N by rewrite hn0.
have hN0 : N = 0 := @current_above_dimension R h2 n m.+1 hlt Full hU N.
rewrite hN0 linear0 addr0 in hdec.
rewrite -hF hN0 current_mass_zero adde0 -hdec.
exact: polyhedral_filling_infimum_le_mass.
Qed.

(** Source for [polyhedral_filling_preliminary_estimate]: Federer 4.2.23,
    p. 419, "Letting G(X) be the above infimum we will first show that
    G(X) <= gamma F_C(X) with gamma = 4n^(2m+4). For this purpose we
    choose N in N_(m+1,C)(R^n) with F_C(X) = M(X - dN) + M(N), ...
    which implies the preliminary estimate", for n > 0. *)
Lemma polyhedral_filling_preliminary_estimate m (K : Index) (V : set X)
    (Z : C m) :
  (0 < n)%N -> (forall x, V x -> norm_domain_interior NX V x) ->
  smooth_compact_carrier K `<=` V -> polyhedral m Z ->
  spt m Z `<=` smooth_compact_carrier K ->
  (polyhedral_filling_infimum V Z <= (gam m)%:E * F m K Z)%E.
Proof.
move=> hn hV hKV hZ hZK.
have hZn : normal m Z := real_polyhedral_union_normal hZ.
have [A [N [[hA hAK] [[hN hNK] [hdec hF]]]]] :=
  @normal_current_flat_minimum_pair R h2 n m Full hU K Z (conj hZn hZK).
have hAZ : A = Z - bd m N by rewrite hdec addrK.
have hF' : F m K Z = (M m (Z - bd m N) + M m.+1 N)%E by rewrite -hAZ hF.
have [r [hr hrV]] :=
  compact_open_tube_margin hV (smooth_compact_is_compact K) hKV.
have hn0 : 0 < n%:R :> R by rewrite ltr0n.
have h4n : 0 < 4 * n%:R :> R by lra.
have he0 : 0 < r / (4 * n%:R) by rewrite divr_gt0.
have eF := hF'.
rewrite -hAZ (normal_current_mass_real hA).1 (normal_current_mass_real hN).1
  -EFinD in eF.
have [eNZ hanz] := polyhedral_filling_normal_mass_real hZn.
have hc0 := polyhedral_filling_constant_ge0 R n m.
have hf0 : 0 <= fine (M m A) + fine (M m.+1 N).
  by apply: addr_ge0; [exact: (normal_current_mass_real hA).2 |
    exact: (normal_current_mass_real hN).2].
have hv0 : 0 <= fine (NM m Z).
  exact: le_trans (normal_current_mass_real hZn).2 hanz.
apply/lee_addgt0Pr => d hd.
have [e [he hee0 hbound]] :=
  polyhedral_filling_small_parameter hd he0 hc0 hf0 hv0.
have hr' : 4 * n%:R * (r / (4 * n%:R)) = r.
  by rewrite mulrC mulfVK // gt_eqF.
have h4e : 4 * n%:R * e <= r.
  by have := ler_wpM2l (ltW h4n) hee0; rewrite hr'.
have hKK : smooth_compact_carrier K `<=` smooth_compact_carrier K by [].
have htube : tube (smooth_compact_carrier K) (4 * n%:R * e) `<=` V.
  move=> x hx; apply: hrV.
  exact: (@euclidean_closed_support_tube_mono R n _ _ _ _ hKK h4e x hx).
have [R1 [R2 [hR1 hR2 hR2V hZR hdisp]]] :=
  polyhedral_filling_deformation_display hn he hZ hZK hN hNK hF' htube.
have eZ : Z - bd m R2 = R1 by rewrite {1}hZR addrK.
have hG := polyhedral_filling_infimum_le Z hR2 hR2V.
rewrite eZ in hG.
apply: le_trans hG _.
apply: le_trans hdisp _.
rewrite eF eNZ -!EFinM -?EFinD lee_fin.
exact: hbound.
Qed.

(** Source for [federer_4_2_23]: Federer 4.2.23, p. 419, "Lemma. If
    C c V c R^n, C is compact, V is open, X in P_m(R^n) and spt X c C,
    then inf{M(X - dY) + M(Y): Y in P_(m+1)(R^n), spt Y c V} does not
    exceed F_C(X)."  Proof, second part: "Next we suppose rho > 0,
    choose N as before, select a compact set K c V for which C c Int K,
    use 4.1.23 twice to obtain P_1 in P_m(R^n), P_2 in P_(m+1)(R^n) with
    spt P_1 u spt P_2 c K, F_K(X - dN - P_1) <= rho, F_K(N - P_2) <= rho,
    M(P_1) <= M(X - dN) + rho, M(P_2) <= M(N) + rho, note that
    X - P_1 - dP_2 in P_m(R^n) with F_K(X - P_1 - dP_2) <=
    F_K(X - dN - P_1) + F_K(N - P_2) <= 2 rho, and apply the preliminary
    estimate with C, X replaced by K, X - P_1 - dP_2 to conclude
    G(X) <= G(P_1 + dP_2) + G(X - P_1 - dP_2) <= M(P_1) + M(P_2) +
    gamma 2 rho <= F_C(X) + (1 + gamma) 2 rho."  Here C is [K] and the
    compact set K of the proof is [D]. *)
Theorem federer_4_2_23 m (K : Index) (V : set X) (Z : C m) :
  smooth_compact_carrier K `<=` V ->
  (forall x, V x -> norm_domain_interior NX V x) ->
  polyhedral m Z -> spt m Z `<=` smooth_compact_carrier K ->
  (ereal_inf [set (M m (Z - bd m Y) + M m.+1 Y)%E | Y in
    [set Y : C m.+1 | polyhedral m.+1 Y /\ spt m.+1 Y `<=` V]]
    <= F m K Z)%E.
Proof.
move=> hKV hV hZ hZK.
change (polyhedral_filling_infimum V Z <= F m K Z)%E.
have [hn0|hn] := eqVneq n 0%N.
  exact: polyhedral_filling_dimension_zero hn0 hZ hZK.
rewrite -lt0n in hn.
have hZn : normal m Z := real_polyhedral_union_normal hZ.
have [A [N [[hA hAK] [[hN hNK] [hdec hF]]]]] :=
  @normal_current_flat_minimum_pair R h2 n m Full hU K Z (conj hZn hZK).
have [D [hKD hDV]] :=
  compact_open_interior_thickening hV (smooth_compact_is_compact K) hKV.
have hKD' : smooth_compact_carrier K `<=` smooth_compact_carrier D.
  move=> x hx.
  exact: (@norm_domain_interior_member R X NX hNX _ x (hKD x hx)).
have hc0 := polyhedral_filling_constant_ge0 R n m.
apply/lee_addgt0Pr => d hd.
have [rho [hrho erho]] : exists rho : R,
    0 < rho /\ rho * (2 * (1 + gam m)) = d.
  exists (d / (2 * (1 + gam m))); split.
    by rewrite divr_gt0 //; lra.
  by rewrite mulfVK // gt_eqF //; lra.
have [P1 [hP1s [hP1F hP1M]]] :=
  @polyhedral_flat_mass_approximation_exists R h2 n m Full hU K D hKD A
    (polyhedral_filling_normal_flat hA hAK) rho hrho.
have [P2 [hP2s [hP2F hP2M]]] :=
  @polyhedral_flat_mass_approximation_exists R h2 n m.+1 Full hU K D hKD N
    (polyhedral_filling_normal_flat hN hNK) rho hrho.
have [hP1n hP1D] :=
  @real_polyhedral_current_normal_support R h2 n m Full hU D P1 hP1s.
have [hP2n hP2D] :=
  @real_polyhedral_current_normal_support R h2 n m.+1 Full hU D P2 hP2s.
have hP1p : polyhedral m P1 by exists D.
have hP2p : polyhedral m.+1 P2 by exists D.
have hP2V : spt m.+1 P2 `<=` V by move=> x /hP2D /hDV.
have hbP2p := polyhedral_filling_boundary_polyhedral hP2p.
have hX'p : polyhedral m (Z - P1 - bd m P2).
  have h1 := @polyhedral_union_linear_combination R h2 n m Full hU (-1) P1 Z
    hP1p hZ.
  rewrite scaleN1r addrC in h1.
  have := @polyhedral_union_linear_combination R h2 n m Full hU (-1)
    (bd m P2) (Z - P1) hbP2p h1.
  by rewrite scaleN1r addrC.
have hX'D : spt m (Z - P1 - bd m P2) `<=` smooth_compact_carrier D.
  move=> x hx.
  have := @current_support_linear_union R h2 n m Full hU (-1) (bd m P2)
    (Z - P1) x.
  rewrite scaleN1r addrC => /(_ hx) [hxb|hx1].
    apply: hP2D.
    exact: (@current_boundary_support_subset R h2 n m Full hU P2 x hxb).
  have := @current_support_linear_union R h2 n m Full hU (-1) P1 Z x.
  rewrite scaleN1r addrC => /(_ hx1) [hxP|hxZ]; first exact: hP1D.
  exact: hKD' _ (hZK _ hxZ).
have eX' : Z - P1 - bd m P2 = (A - P1) + bd m (N - P2).
  rewrite hdec (linB (hom_linear (bd m))) addrA.
  by rewrite (addrAC A).
have hF2 : (F m D (bd m (N - P2)%R) <= rho%:E)%E :=
  le_trans (@current_flat_boundary_bound R h2 n m Full hU D (N - P2)) hP2F.
have hX'F : (F m D (Z - P1 - bd m P2) <= (rho + rho)%:E)%E.
  rewrite eX' EFinD.
  apply: le_trans _ (leeD hP1F hF2).
  apply: current_flat_finite_triangle.
    exact: le_lt_trans hP1F (ltry _).
  exact: le_lt_trans hF2 (ltry _).
have hG2 := polyhedral_filling_preliminary_estimate hn hV hDV hX'p hX'D.
have hc0E : (0 <= (gam m)%:E)%E by rewrite lee_fin.
have hG2' : (polyhedral_filling_infimum V (Z - P1 - bd m P2) <=
    (gam m)%:E * (rho + rho)%:E)%E.
  exact: le_trans hG2 (lee_wpmul2l hc0E hX'F).
have eD : Z - P1 - bd m P2 = Z - (P1 + bd m P2) by rewrite opprD addrA.
have eZ : Z = P1 + bd m P2 + (Z - P1 - bd m P2) by rewrite eD subrKC.
have hsub := polyhedral_filling_infimum_add V (P1 + bd m P2)
  (Z - P1 - bd m P2).
rewrite -eZ in hsub.
have hG1 := polyhedral_filling_infimum_le (P1 + bd m P2) hP2p hP2V.
rewrite addrK in hG1.
have eP1 := (normal_current_mass_real hP1n).1.
have eP2 := (normal_current_mass_real hP2n).1.
have eA := (normal_current_mass_real hA).1.
have eN := (normal_current_mass_real hN).1.
rewrite eP1 eA -EFinD lee_fin in hP1M.
rewrite eP2 eN -EFinD lee_fin in hP2M.
have eF := hF.
rewrite eA eN -EFinD in eF.
apply: le_trans hsub _.
apply: le_trans (leeD hG1 hG2') _.
rewrite eP1 eP2 -eF -!EFinM -?EFinD lee_fin.
lra.
Qed.
End NormalMassPolyhedralLemma.
