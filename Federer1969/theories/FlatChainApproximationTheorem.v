(** Federer (1969), 4.2.22, p. 418: the theorem on integral flat chains.
    Printed statement.  "If T in F_m(R^n) and K is a compact subset of
    R^n with spt T c Int K, then T in F_(m,K)(R^n) and for each eps > 0
    there exists
      P in P_m(R^n) with F_K(P - T) <= eps,  M(P) <= M(T) + eps."
    The first part of the printed proof is formalised in
    FlatChainApproximationDecomposition.v.  The last paragraph reads:
    "In case M(T) < oo, then T in R_(m,K)(R^n) by 4.2.16(3), and since
     I_(m,K)(R^n) is M dense in R_(m,K)(R^n) the second conclusion
     follows from 4.2.21.
       In case M(T) = oo the second conclusion follows from 4.2.9."
    Here R_(m,K) is the script R and I_(m,K) the bold I of 4.1.24,
    p. 381.
    The formal proof [federer_4_2_22] follows the printed one with these
    adjustments.
    (a) If spt T is empty, then T = 0 and P = 0 serves
        ([flat_chain_approximation_empty]).  Otherwise u(x) =
        dist(x, spt T) is the distance to the closed nonempty set spt T
        (MetricSetDistanceSealed.v), with {x: u(x) <= r} the closed tube
        of radius r about spt T ([flat_chain_approximation_distance]).
    (b) delta > 0 is chosen with {x: u(x) <= 4 delta} c Int K, and the
        decomposition of the first part is applied with the compact set
        K_1 = {x: u(x) <= 2 delta} in place of K.  This gives T in
        F_(m,K_1)(R^n), hence T in F_(m,K)(R^n) because K_1 c K; moreover
        spt T c Int K_1 and K_1 c Int K.
    (c) 4.2.21 is applied with K to a current Z in I_(m,K_1)(R^n) with
        F_K(Z - T) <= eps/2 and M(Z) <= M(T) + eps/2
        ([flat_chain_approximation_integral]).  It gives P with
        F_K(P - Z) <= eps/2 and, by its proof, M(P) <= M(Z) + eps/2
        ([integral_approximation_mass_corollary]); the printed statement
        of 4.2.21 bounds N(P), not M(P).
    (d) In case M(T) < oo, Z comes from the M density of I_(m,K_1)(R^n)
        in R_(m,K_1)(R^n), after T in R_(m,K_1)(R^n) by 4.2.16(3).  The
        latter is applied with a closed ball, a compact Lipschitz
        neighbourhood retract as 4.2.16 requires, and K_1 is recovered
        by 4.1.28 and 4.1.29 since spt T c Int K_1.  In case M(T) = oo
        the book refers to 4.2.9.  Here the terms of T = R + dS with
        R in R_(m,K_1)(R^n) and S in R_(m+1,K_1)(R^n) are approximated in
        mass by Q_1 in I_(m,K_1)(R^n) and Q_2 in I_(m+1,K_1)(R^n), and
        Z = Q_1 + dQ_2; 4.2.21 itself rests on 4.2.20 and 4.2.9. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm InnerMetric
  InnerNormTopologyAdapters HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP MetricSetDistanceUP
  MetricSetDistanceBasic MetricSetDistanceSealed SmoothCompactSet
  EuclideanClosedSupportTube CurrentCompactTubeIndex CurrentSpaces
  CurrentBoundary CurrentSupportGeometry CurrentWholeSupportClosed
  CurrentSupportExtensionality CurrentMassSealed CurrentMassFiniteAlgebra
  CurrentSliceCutoff RectifiableCurrentApproximationUP
  RectifiableCurrentBasic RectifiableCurrentWitnesses
  RectifiableCurrentAlgebra RectifiableCurrentNegate
  RectifiableImageIntegral IntegralCurrentClassesUP
  IntegralCurrentInclusions IntegralCurrentMonotone IntegralCurrentAlgebra
  PolyhedralCurrentUnion IntegralFlatSizeUP IntegralFlatSizeSealed
  IntegralFlatSizeTriangle BoundaryRectifiabilityLocalReplacement
  IntegralClosureStatements IntegralClosureBall
  IntegralClosureUnconditional AdmissibleDeformationUP
  AdmissibleDeformationLimit AdmissibleDeformationRectifiableIndex
  IntegralApproximationCorollary FlatChainApproximationStatement
  FlatChainApproximationDecomposition.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FlatChainApproximationTheorem.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation XE := (inner_metric_space hB).
Local Notation NX := (inner_norm hB).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation IntK K :=
  (norm_domain_interior NX (smooth_compact_carrier K)).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation bd p T := (@current_boundary R h2 n p Full hFull T).
Local Notation spt p T := (@current_support R h2 n Full hFull p T).
Local Notation integral p T := (@is_integral_current R h2 n Full hFull p T).
Local Notation integral_polyhedral p T :=
  (@is_integral_polyhedral_current R h2 n p Full hFull T).
Local Notation Rect p K T :=
  (@is_rectifiable_current_supported_in R h2 n p Full hFull K T).
Local Notation Integral p K T :=
  (@is_integral_current_supported_in R h2 n Full hFull p K T).
Local Notation IFlat p K T :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull p K T).
Local Notation Size p K T hT :=
  (@IntegralFlatSize.value R h2 n p Full hFull K T hT).
Local Notation tube := (@euclidean_closed_support_tube R n).

(** Source for [flat_chain_approximation_distance]: supporting lemma for
    "Letting u(x) = dist(x, spt T) for x in R^n" and "delta > 0 with
    {x: u(x) <= 2 delta} c K", Federer 4.2.22, p. 418: for a closed
    nonempty subset A of R^n the function u = dist( , A) is nonnegative
    and Lipschitzian with Lip(u) <= 1, it vanishes on A, and
    {x: u(x) <= r} is the closed tube of radius r about A. *)
Lemma flat_chain_approximation_distance (A : set X) :
  @closed XT A -> A !=set0 ->
  exists u : X -> R, [/\ is_admissible_weight u,
    forall x y, u x <= u y + NX (x - y),
    forall x, A x -> u x = 0 &
    forall r, tube A r = [set x | u x <= r]].
Proof.
move=> hA hNE.
have hAE : @closed XE A := (inner_norm_closedP hB A).2 hA.
have hd := @MetricSetDistance.laws R XE A hNE.
exists (@MetricSetDistance.value R XE A hNE); split.
- split; first exact: metric_set_distance_nonnegative hd.
  exists 1; split; first exact: ltr01.
  split; first exact: ler01.
  move=> x y _ _.
  rewrite real_line_metric_distanceE real_norm_metric_distanceE mul1r.
  exact: metric_set_distance_lipschitz_one hd x y.
- move=> x y; rewrite -lerBlDl.
  exact: metric_set_distance_subtract_bound hd x y.
- move=> x hx; exact: metric_set_distance_member hd x hx.
- move=> r; exact: euclidean_closed_support_tube_distance hAE hNE hd.
Qed.

(** Source for [flat_chain_approximation_empty]: supporting lemma for
    Federer 4.2.22, p. 418, in the case spt T = empty, which the printed
    proof does not treat separately ("u(x) = dist(x, spt T)"): then
    T = 0, T is in F_(m,K)(R^n), and P = 0 has F_K(P - T) = 0 and
    M(P) = M(T). *)
Lemma flat_chain_approximation_empty (m : nat) (K : Index) (T : C m) :
  ~ (exists x, spt m T x) ->
  IFlat m K T /\ forall eps : R, 0 < eps ->
  exists P : C m, [/\ integral_polyhedral m P, IFlat m K (P - T),
    forall hPT : IFlat m K (P - T), Size m K (P - T) hPT <= eps &
    (M m P <= M m T + eps%:E)%E].
Proof.
move=> hE.
have -> : T = 0.
  apply/(@current_empty_support_iff_zero R h2 n m Full hFull T)=> x hx.
  by exfalso; apply: hE; exists x.
have h0 := @integral_flat_current_zero_supported R h2 n Full hFull K m.
split; first exact: h0.
move=> eps heps; exists 0; split.
- exact: integral_polyhedral_union_zero.
- by rewrite subrr.
- rewrite subrr=> hPT.
  have e0 : (0 : C m) = 0 + bd m 0 by rewrite linear0 addr0.
  have hLow := @integral_flat_size_lower R h2 n m Full hFull K 0
    (Size m K 0 hPT) (@IntegralFlatSize.laws R h2 n m Full hFull K 0 hPT)
    0 0 (@rectifiable_current_zero R h2 n m Full hFull K)
    (@rectifiable_current_zero R h2 n m.+1 Full hFull K) e0.
  rewrite !current_mass_zero adde0 lee_fin in hLow.
  exact: le_trans hLow (ltW heps).
- by apply: leeDl; rewrite lee_fin; exact: ltW.
Qed.

(** Source for [flat_chain_approximation_integral]: the last paragraph
    of the proof of Federer 4.2.22, p. 418, up to the application of
    4.2.21: "In case M(T) < oo, then T in R_(m,K)(R^n) by 4.2.16(3), and
    since I_(m,K)(R^n) is M dense in R_(m,K)(R^n) ..." and "In case
    M(T) = oo the second conclusion follows from 4.2.9."  For T in
    F_(m,K_1)(R^n) with spt T c Int K_1 and K_1 c K it gives Z in
    I_(m,K_1)(R^n) with F_K(Z - T) <= eps and M(Z) <= M(T) + eps.  In
    case M(T) = oo the two terms of T = R + dS are approximated in mass
    by integral currents (4.1.24, p. 381) instead of applying 4.2.9. *)
Lemma flat_chain_approximation_integral (m : nat) (K1 K : Index)
    (T : C m) (eps : R) :
  smooth_compact_carrier K1 `<=` smooth_compact_carrier K ->
  IFlat m K1 T -> (forall x, spt m T x -> IntK K1 x) -> 0 < eps ->
  exists Z : C m, [/\ Integral m K1 Z, IFlat m K (Z - T),
    forall hZT : IFlat m K (Z - T), Size m K (Z - T) hZT <= eps &
    (M m Z <= M m T + eps%:E)%E].
Proof.
move=> hKK hT hInt heps.
have hNeg p (Y Y' : C p) : M p (Y - Y') = M p (Y' - Y).
  by rewrite -opprB current_slice_cutoff_mass_negate.
case: (ltP (M m T) +oo%E)=> hTM.
- have [c0 [hc0 [hK1B _]]] := integral_closure_common_ball K1 K1.
  have hRet := integral_closure_ball_retract (0 : X) hc0.
  have hTB := integral_flat_current_compact_monotone hK1B hT.
  have hTR := (@federer_4_2_16_3_unconditional R h2 n m
    (closed_ball_index (0 : X) c0) hRet T).1 (conj hTB hTM).
  have hTR0 : @is_rectifiable_current R h2 n Full hFull m T.
    by exists (closed_ball_index (0 : X) c0).
  have hTR1 : Rect m K1 T := rectifiable_current_interior_index hTR0 hInt.
  have [Z [hZ hZM]] := integral_current_mass_dense_in_rectifiable hTR1 heps.
  have hD : Rect m K (Z - T) := rectifiable_current_compact_monotone hKK
    (rectifiable_current_add (integral_current_is_rectifiable_supported hZ)
      (rectifiable_current_negate hTR1)).
  have h0 := @rectifiable_current_zero R h2 n m.+1 Full hFull K.
  have eD : Z - T = (Z - T) + bd m 0 by rewrite linear0 addr0.
  exists Z; split; first exact: hZ.
  + by exists (Z - T), 0.
  + move=> hZT.
    have hLow := @integral_flat_size_lower R h2 n m Full hFull K (Z - T)
      (Size m K (Z - T) hZT)
      (@IntegralFlatSize.laws R h2 n m Full hFull K (Z - T) hZT)
      (Z - T) 0 hD h0 eD.
    rewrite current_mass_zero adde0 hNeg in hLow.
    by have := le_lt_trans hLow hZM; rewrite lte_fin; exact: ltW.
  + have eZ : Z = T + (Z - T) by rewrite addrC subrK.
    rewrite {1}eZ; apply: le_trans (admissible_mass_triangle _ _) _.
    by apply: leeD2l; rewrite hNeg; exact: ltW.
- have eM : M m T = +oo%E by apply/eqP; rewrite eq_le leey hTM.
  case: hT=> [A [S [hA [hS eT]]]].
  have er := splitr eps.
  have heps2 : 0 < eps / 2 by lra.
  have [Q1 [hQ1 hQ1M]] := integral_current_mass_dense_in_rectifiable hA heps2.
  have [Q2 [hQ2 hQ2M]] := integral_current_mass_dense_in_rectifiable hS heps2.
  have hD1 : Rect m K (Q1 - A) := rectifiable_current_compact_monotone hKK
    (rectifiable_current_add (integral_current_is_rectifiable_supported hQ1)
      (rectifiable_current_negate hA)).
  have hD2 : Rect m.+1 K (Q2 - S) := rectifiable_current_compact_monotone hKK
    (rectifiable_current_add (integral_current_is_rectifiable_supported hQ2)
      (rectifiable_current_negate hS)).
  have eD : Q1 + bd m Q2 - T = (Q1 - A) + bd m (Q2 - S).
    by rewrite eT linearB /= opprD addrACA.
  exists (Q1 + bd m Q2); split.
  + exact: integral_current_add_supported hQ1
      (integral_current_boundary_supported hQ2).
  + by rewrite eD; exists (Q1 - A), (Q2 - S).
  + rewrite eD=> hZT.
    have hLow := @integral_flat_size_lower R h2 n m Full hFull K _
      (Size m K _ hZT) (@IntegralFlatSize.laws R h2 n m Full hFull K _ hZT)
      (Q1 - A) (Q2 - S) hD1 hD2 (erefl _).
    rewrite (hNeg _ Q1) (hNeg _ Q2) in hLow.
    have := le_lt_trans hLow (lteD hQ1M hQ2M).
    by rewrite -EFinD lte_fin -er; exact: ltW.
  + by rewrite eM addye // leey.
Qed.

(** Source for [federer_4_2_22]: Federer 4.2.22, p. 418 (Theorem): "If
    T in F_m(R^n) and K is a compact subset of R^n with spt T c Int K,
    then T in F_(m,K)(R^n) and for each eps > 0 there exists
      P in P_m(R^n) with F_K(P - T) <= eps,  M(P) <= M(T) + eps."
    The proof is the printed one with the adjustments (a)-(d) of the
    header of this file. *)
Theorem federer_4_2_22 (m : nat) :
  flat_chain_approximation_4_2_22_statement h2 n m.
Proof.
move=> K T hT hInt.
case: (pselect (exists x, spt m T x))=> [hNE|hE]; last first.
  exact: flat_chain_approximation_empty.
have hKT : spt m T `<=` smooth_compact_carrier K.
  by move=> x hx; exact: (norm_domain_interior_member hNX (hInt x hx)).
have hTc := current_support_compact_bound hKT.
have [u [hu hu1 hu0 hTube]] := flat_chain_approximation_distance
  (@current_whole_support_closed R h2 n m hFull T) hNE.
have [dt [hdt hdtK]] := integral_approximation_interior_tube hTc hInt.
have [delta [hd hd4]] : exists delta : R, 0 < delta /\ dt = 4 * delta.
  exists (dt / 2 / 2); have e1 := splitr dt; have e2 := splitr (dt / 2).
  by split; lra.
pose K0 : Index := @Build_smooth_compact_set R X NX hNX Full (spt m T)
  (fun _ _ => Logic.I) hTc.
pose K1 : Index := @current_compact_closed_tube_index R n Full K0
  (2 * delta) (fun _ _ => Logic.I).
have hK1 : forall x, u x <= 2 * delta -> smooth_compact_carrier K1 x.
  by move=> x hx; change (tube (spt m T) (2 * delta) x); rewrite hTube.
have hK1K : forall x, smooth_compact_carrier K1 x -> IntK K x.
  move=> x hx; have hx' : tube (spt m T) (2 * delta) x := hx.
  rewrite hTube /= in hx'; apply: hdtK; rewrite hTube /= hd4; lra.
have hK1sub : smooth_compact_carrier K1 `<=` smooth_compact_carrier K.
  by move=> x hx; exact: (norm_domain_interior_member hNX (hK1K x hx)).
have [r [hdr hr2 [A [S [hA hS eT _ _]]]]] :=
  @flat_chain_approximation_decomposition R h2 n u hu m K1 T delta hT hu1
    hu0 hd hK1.
have hT1 : IFlat m K1 T by exists A, S.
have hIntK1 : forall x, spt m T x -> IntK K1 x.
  move=> x hx.
  apply: (flat_chain_approximation_sublevel_interior hu1 hK1 hr2).
  by rewrite (hu0 x hx); lra.
split; first exact: (integral_flat_current_compact_monotone hK1sub hT1).
move=> eps heps.
have er := splitr eps.
have heps2 : 0 < eps / 2 by lra.
have [Z [hZ1 hZ2 hZ3 hZ4]] :=
  flat_chain_approximation_integral hK1sub hT1 hIntK1 heps2.
have hZint : integral m Z by exists K1.
have hZspt : forall x, spt m Z x -> IntK K x.
  move=> x hx; apply: hK1K.
  apply: (rectifiable_current_support
    (integral_current_is_rectifiable_supported hZ1)).
  exact: hx.
have [P [hP1 hP2 hP3 _ hP5]] :=
  @integral_approximation_mass_corollary R h2 n m K Z (eps / 2) hZint heps2
    hZspt.
have eP : P - T = (P - Z) + (Z - T) by rewrite addrA subrK.
exists P; split; first exact: hP1.
- by rewrite eP; exact: (integral_flat_current_add_supported hP2 hZ2).
- rewrite eP=> hPT.
  apply: le_trans (@integral_flat_size_subadditive R h2 n m Full hFull K
    (P - Z) (Z - T) hP2 hZ2 hPT) _.
  have hz1 := hP3 hP2; have hz2 := hZ3 hZ2; lra.
- apply: le_trans hP5 _.
  apply: le_trans (leeD2r _ hZ4) _.
  by rewrite -addeA -EFinD -er.
Qed.
End FlatChainApproximationTheorem.
