(** Federer (1969), 4.2.24, p. 420: if T in N_m(R^n), rho > 0, K is a
    compact subset of R^n and spt T c Int K, then there exists
    P in P_m(R^n) with F_K(P - T) <= rho, N(P) <= N(T) + rho.
    This is the replacement of M by N in the conclusion of 4.1.23
    announced on p. 380.  The currents are those of the whole space R^n.
    The case m = 0, left implicit in the book ("Assuming m > 0"), is
    4.1.23 itself, since N = M in degree 0.
    Divergence.  The final display of the proof reads "F_K(P - T) <=
    F_K(P - P_1) + M(Y) < rho"; since P - P_1 = Y, the first term is to
    be read F_K(P_1 - T), which is the estimate proved below. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology lra ring zify.
From Federer Require Import Hom Bilinear RealNormUP NormMetric
  NormDifferentialUP InnerNorm InnerNormInequalities HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  SmoothCompactSet SmoothCompactInteriorThickening CurrentSpaces
  CurrentBoundary CurrentBoundarySquared CurrentBoundarySupport
  CurrentMassSealed CurrentMassBasic CurrentMassFiniteAlgebra
  CurrentSupportGeometry CurrentSupportLinearUnion CurrentFlatNorm
  CurrentFlatFiniteArithmetic CurrentFlatBoundary CurrentFlatCompactMonotone
  CurrentFlatMassComparison CurrentSliceFlatLength FlatCurrentsUP
  NormalCurrentsUP NormalCurrentLinear NormalCurrentBoundary
  IntegralCurrentInclusions PolyhedralCurrentAlgebra PolyhedralCurrentUnion
  PolyhedralCurrentBoundary PolyhedralNormal PolyhedralApproximationUP
  PolyhedralApproximationExistence NormalMassPolyhedralInfimum
  NormalMassPolyhedralDeformation NormalMassPolyhedralLemma.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalMassPolyhedralTheorem.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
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

(** Source for [normal_mass_polyhedral_support_index]: Federer 4.2.24,
    p. 420, "apply 4.1.23 twice": T in N_m(R^n) has compact support
    (4.1.7, p. 358), which serves as the compact set K of 4.1.23,
    p. 379, "T in F_(m,K)(U)". *)
Lemma normal_mass_polyhedral_support_index p (T : C p) : normal p T ->
  exists KT : Index, smooth_compact_carrier KT = spt p T.
Proof.
move=> hT.
exists (@Build_smooth_compact_set R X NX hNX Full (spt p T)
  (fun _ _ => Logic.I) (proj2 hT)).
exact: erefl.
Qed.

(** Source for [normal_mass_polyhedral_approximation_zero]: Federer
    4.2.24, p. 420, "If T in N_m(R^n), rho > 0, K is a compact subset of
    R^n and spt T c Int K, then there exists P in P_m(R^n) with
    F_K(P - T) <= rho, N(P) <= N(T) + rho", for m = 0, where N = M
    (4.1.7, p. 358) and the conclusion is that of 4.1.23, p. 379. *)
Lemma normal_mass_polyhedral_approximation_zero (T : C 0) (rho : R)
    (K : Index) :
  normal 0 T -> 0 < rho ->
  (forall x, spt 0 T x ->
    norm_domain_interior NX (smooth_compact_carrier K) x) ->
  exists P : C 0, [/\ polyhedral 0 P, (F 0 K (P - T) <= rho%:E)%E &
    (NM 0 P <= NM 0 T + rho%:E)%E].
Proof.
move=> hT hrho hTK.
have [KT eKT] := normal_mass_polyhedral_support_index hT.
have hKT : forall x, smooth_compact_carrier KT x ->
    norm_domain_interior NX (smooth_compact_carrier K) x.
  by move=> x; rewrite eKT; exact: hTK.
have hTf : @is_flat_current_supported_in R h2 n 0 Full hU KT T.
  by apply: polyhedral_filling_normal_flat hT _; rewrite eKT.
have [P [hPs [hPF hPM]]] :=
  @polyhedral_flat_mass_approximation_exists R h2 n 0 Full hU KT K hKT T hTf
    rho hrho.
exists P; split.
- by exists K.
- by rewrite current_flat_norm_difference_swap.
- exact: hPM.
Qed.

(** Source for [normal_mass_polyhedral_approximation_positive]: Federer
    4.2.24, p. 420, "Assuming m > 0 we choose a compact set C c Int K for
    which spt T c Int C, apply 4.1.23 twice to obtain P_1 in P_m(R^n),
    P_2 in P_(m-1)(R^n) with spt P_1 u spt P_2 c C, F_C(T - P_1) <
    rho/4, F_C(dT - P_2) < rho/4, M(P_1) < M(T) + rho/4, M(P_2) <
    M(dT) + rho/4, note that P_2 - dP_1 in P_(m-1)(R^n) with
    F_C(P_2 - dP_1) <= F_C(P_2 - dT) + F_C(T - P_1) < rho/2, use 4.2.23
    to secure Y in P_m(R^n) with spt Y c Int K and M(P_2 - dP_1 - dY) +
    M(Y) < rho/2, let P = P_1 + Y and conclude F_K(P - T) <=
    F_K(P - P_1) + M(Y) < rho, N(P) <= M(P_1) + M(Y) + M(dP_1 + dY -
    P_2) + M(P_2) < N(T) + rho."  Here C is [D], 4.1.23 is applied with
    eps = rho/8, and F_K(P - P_1) is read F_K(P_1 - T). *)
Lemma normal_mass_polyhedral_approximation_positive j (T : C j.+1)
    (rho : R) (K : Index) :
  normal j.+1 T -> 0 < rho ->
  (forall x, spt j.+1 T x ->
    norm_domain_interior NX (smooth_compact_carrier K) x) ->
  exists P : C j.+1, [/\ polyhedral j.+1 P,
    (F j.+1 K (P - T) <= rho%:E)%E & (NM j.+1 P <= NM j.+1 T + rho%:E)%E].
Proof.
move=> hT hrho hTK.
pose IntK := norm_domain_interior NX (smooth_compact_carrier K).
have hIo : forall x, IntK x -> norm_domain_interior NX IntK x.
  by move=> x hx; exact: (norm_domain_interior_open hx).
have [D [hTD hDI]] := compact_open_interior_thickening hIo (proj2 hT) hTK.
have hDK : smooth_compact_carrier D `<=` smooth_compact_carrier K.
  move=> x /hDI hx.
  exact: (@norm_domain_interior_member R X NX hNX _ x hx).
have [KT eKT] := normal_mass_polyhedral_support_index hT.
have hKTD : forall x, smooth_compact_carrier KT x ->
    norm_domain_interior NX (smooth_compact_carrier D) x.
  by move=> x; rewrite eKT; exact: hTD.
have hbT := @normal_current_boundary R h2 n Full hU j T hT.
have hbTKT : spt j (bd j T) `<=` smooth_compact_carrier KT.
  rewrite eKT; exact: (@current_boundary_support_subset R h2 n j Full hU T).
have hTf : @is_flat_current_supported_in R h2 n j.+1 Full hU KT T.
  by apply: polyhedral_filling_normal_flat hT _; rewrite eKT.
have hbTf : @is_flat_current_supported_in R h2 n j Full hU KT (bd j T).
  exact: polyhedral_filling_normal_flat hbT hbTKT.
have [e8 [he8 ee8]] : exists e : R, 0 < e /\ 8 * e = rho.
  by exists (rho / 8); split; lra.
have [P1 [hP1s [hP1F hP1M]]] :=
  @polyhedral_flat_mass_approximation_exists R h2 n j.+1 Full hU KT D hKTD
    T hTf e8 he8.
have [P2 [hP2s [hP2F hP2M]]] :=
  @polyhedral_flat_mass_approximation_exists R h2 n j Full hU KT D hKTD
    (bd j T) hbTf e8 he8.
have [hP1n hP1D] :=
  @real_polyhedral_current_normal_support R h2 n j.+1 Full hU D P1 hP1s.
have [hP2n hP2D] :=
  @real_polyhedral_current_normal_support R h2 n j Full hU D P2 hP2s.
have hP1p : polyhedral j.+1 P1 by exists D.
have hP2p : polyhedral j P2 by exists D.
have hbP1p := polyhedral_filling_boundary_polyhedral hP1p.
have hXp : polyhedral j (P2 - bd j P1).
  have := @polyhedral_union_linear_combination R h2 n j Full hU (-1)
    (bd j P1) P2 hbP1p hP2p.
  by rewrite scaleN1r addrC.
have hXD : spt j (P2 - bd j P1) `<=` smooth_compact_carrier D.
  move=> x hx.
  have := @current_support_linear_union R h2 n j Full hU (-1) (bd j P1) P2 x.
  rewrite scaleN1r addrC => /(_ hx) [hxb|hxP]; last exact: hP2D.
  apply: hP1D.
  exact: (@current_boundary_support_subset R h2 n j Full hU P1 x hxb).
have eX : P2 - bd j P1 = (P2 - bd j T) + bd j (T - P1).
  by rewrite (linB (hom_linear (bd j))) addrA subrK.
have hXF : (F j D (P2 - bd j P1) <= (e8 + e8)%:E)%E.
  have hF1 : (F j D (P2 - bd j T) <= e8%:E)%E.
    by rewrite current_flat_norm_difference_swap.
  have hF2 : (F j D (bd j (T - P1)%R) <= e8%:E)%E :=
    le_trans (@current_flat_boundary_bound R h2 n j Full hU D (T - P1)) hP1F.
  rewrite eX EFinD.
  apply: le_trans _ (leeD hF1 hF2).
  apply: current_flat_finite_triangle.
    exact: le_lt_trans hF1 (ltry _).
  exact: le_lt_trans hF2 (ltry _).
have hG := federer_4_2_23 hDI hIo hXp hXD.
have hq : ((e8 + e8)%:E < (4 * e8)%:E)%E by rewrite lte_fin; lra.
have [_ [Y [hYp hYV] <-] hlt] :=
  ereal_inf_lt (le_lt_trans hG (le_lt_trans hXF hq)).
have hYn := real_polyhedral_union_normal hYp.
have hYK : spt j.+1 Y `<=` smooth_compact_carrier K.
  move=> x /hYV hx.
  exact: (@norm_domain_interior_member R X NX hNX _ x hx).
have hbYp := polyhedral_filling_boundary_polyhedral hYp.
have hXYp : polyhedral j (P2 - bd j P1 - bd j Y).
  have := @polyhedral_union_linear_combination R h2 n j Full hU (-1)
    (bd j Y) (P2 - bd j P1) hbYp hXp.
  by rewrite scaleN1r addrC.
have hXYn := real_polyhedral_union_normal hXYp.
rewrite (normal_current_mass_real hXYn).1 (normal_current_mass_real hYn).1
  -EFinD lte_fin in hlt.
have hXY0 := (normal_current_mass_real hXYn).2.
rewrite (normal_current_mass_real hP1n).1 (normal_current_mass_real hT).1
  -EFinD lee_fin in hP1M.
rewrite (normal_current_mass_real hP2n).1 (normal_current_mass_real hbT).1
  -EFinD lee_fin in hP2M.
exists (P1 + Y); split.
- have := @polyhedral_union_linear_combination R h2 n j.+1 Full hU 1 P1 Y
    hP1p hYp.
  by rewrite scale1r.
- have hFP1 : (F j.+1 K (P1 - T) <= e8%:E)%E.
    apply: le_trans
      (@current_flat_compact_monotone R h2 n j.+1 Full hU D K hDK (P1 - T)) _.
    by rewrite current_flat_norm_difference_swap.
  have hFY : (F j.+1 K Y <= (fine (M j.+1 Y))%:E)%E.
    rewrite -(normal_current_mass_real hYn).1.
    exact: (@current_flat_norm_le_mass R h2 n j.+1 Full hU K Y hYK).
  have hfin1 : (F j.+1 K (P1 - T) < +oo)%E := le_lt_trans hFP1 (ltry _).
  have hfin2 : (F j.+1 K Y < +oo)%E := le_lt_trans hFY (ltry _).
  have eP : P1 + Y - T = (P1 - T) + Y by rewrite addrAC.
  rewrite eP.
  apply: le_trans (current_flat_finite_triangle hfin1 hfin2) _.
  apply: le_trans (leeD hFP1 hFY) _.
  rewrite -EFinD lee_fin.
  lra.
- have hPn : normal j.+1 (P1 + Y).
    have := @normal_current_linear R h2 n Full hU j.+1 1 P1 Y hP1n hYn.
    by rewrite scale1r.
  have [eNP _] := polyhedral_filling_normal_mass_real hPn.
  have [eNT _] := polyhedral_filling_normal_mass_real hT.
  rewrite eNP eNT -EFinD lee_fin.
  rewrite !polyhedral_filling_normal_mass_fine // (linD (hom_linear (bd j))).
  have r1 := polyhedral_filling_fine_triangle hP1n hYn.
  have hbP1n := @normal_current_boundary R h2 n Full hU j P1 hP1n.
  have hbYn := @normal_current_boundary R h2 n Full hU j Y hYn.
  have hB0 : normal j (bd j P1 + bd j Y).
    have := @normal_current_linear R h2 n Full hU j 1 (bd j P1) (bd j Y)
      hbP1n hbYn.
    by rewrite scale1r.
  have hB1 : normal j (bd j P1 + bd j Y - P2).
    have := @normal_current_linear R h2 n Full hU j (-1) P2
      (bd j P1 + bd j Y) hP2n hB0.
    by rewrite scaleN1r addrC.
  have r2 := polyhedral_filling_fine_triangle hB1 hP2n.
  rewrite subrK in r2.
  have eneg : bd j P1 + bd j Y - P2 = - (P2 - bd j P1 - bd j Y).
    by rewrite !opprB addrCA addrA.
  rewrite eneg (@current_mass_negate R h2 n j Full hU) in r2.
  lra.
Qed.

(** Source for [federer_4_2_24]: Federer 4.2.24, p. 420, "Theorem. If
    T in N_m(R^n), rho > 0, K is a compact subset of R^n and
    spt T c Int K, then there exists P in P_m(R^n) with F_K(P - T) <=
    rho, N(P) <= N(T) + rho."; also the forward reference of 4.1.23,
    p. 380, "(We will show in 4.2.24 that M may be replaced by N in the
    conclusion of 4.1.23.)" *)
Theorem federer_4_2_24 m (T : C m) (rho : R) (K : Index) :
  normal m T -> 0 < rho ->
  (forall x, spt m T x ->
    norm_domain_interior NX (smooth_compact_carrier K) x) ->
  exists P : C m, [/\ polyhedral m P, (F m K (P - T) <= rho%:E)%E &
    (NM m P <= NM m T + rho%:E)%E].
Proof.
case: m T => [|j] T.
  exact: normal_mass_polyhedral_approximation_zero.
exact: normal_mass_polyhedral_approximation_positive.
Qed.
End NormalMassPolyhedralTheorem.
