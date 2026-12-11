(** Federer (1969), 4.2.17, p. 415: "For each member T of the set in (1)
    we apply 4.2.9 and infer P in Phi_1, ... T = f_# T = f_# P + f_# Q +
    df_# S".  For a compact set K, 0 < eps <= 1 and c the deformation
    theorem 4.2.9, p. 406, decomposes every T in N_(m,K)(R^n) with
    N(T) <= c as T = P + Q + dS, where P lies in a fixed finite
    dimensional space spanned by normal currents Y_j (FlatCompactnessCubes.v)
    with coefficients bounded by a constant B, all supports lie in
    {x : dist(x, K) <= 2 n eps}, and
      M(Q) <= gamma eps c,   M(S) <= gamma eps c,   gamma = 2 n^(2m+2),
    by 4.2.9(2), (3) and N(T) = M(T) + M(dT) <= c (4.1.7, p. 358).  If
    T is an integral current, so are P, Q and S (4.2.9(6)).  The book
    estimates N(P) <= 4 n^(2m+2) c ("N(P) <= 4n^(2m+2)c" in the
    definition of Phi_1); here only the bound on the coefficients of P
    is used. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet CurrentSpaces CurrentBoundary
  CurrentBoundarySupport CurrentSupportGeometry CurrentSupportLinearUnion
  CurrentMassSealed CurrentMassBasic CurrentMassFiniteAlgebra
  NormalCurrentsUP NormalCurrentLinear NormalCurrentBoundary
  IntegralCurrentClassesUP IntegralCurrentInclusions
  IntegralCurrentUnionInclusions PolyhedralCurrentUnion
  EuclideanClosedSupportTube CurrentCompactTubeIndex CubicalSkeleton
  DeformationTheoremStatement DeformationTheoremPolyhedral
  NormalMassPolyhedralInfimum NormalMassPolyhedralDeformation
  FlatCompactnessCubes.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FlatCompactnessDeformation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation bd p T := (@current_boundary R h2 n p Full hFull T).
Local Notation spt p T := (@current_support R h2 n Full hFull p T).
Local Notation N p T := (@current_normal_mass R h2 n Full hFull p T).
Local Notation normal p T := (@is_normal_current R h2 n Full hFull p T).
Local Notation integral p T := (@is_integral_current R h2 n Full hFull p T).
Local Notation Normal p K T :=
  (@normal_currents_supported_in R h2 n Full hFull p K T).
Local Notation Integral p K T :=
  (@is_integral_current_supported_in R h2 n Full hFull p K T).
Local Notation tube := (@euclidean_closed_support_tube R n).
Local Notation g := (@deformation_theorem_constant R n).
Local Notation mreal p T := (@normal_current_mass_real R h2 n hFull p T).

(** Source for [flat_compactness_constant_ge0]: the constant
    gamma = 2 n^(2m+2) of Federer 4.2.9, p. 406, is nonnegative. *)
Lemma flat_compactness_constant_ge0 m : 0 <= g m.
Proof.
by rewrite /deformation_theorem_constant mulr_ge0 ?ler0n // exprn_ge0 ?ler0n.
Qed.

(** Source for [flat_compactness_tube_support]: Federer 4.2.9(4),
    p. 406, "spt P u spt S c {x : dist(x, spt T) <= 2 n eps}", with
    spt T c K: the supports lie in {x : dist(x, K) <= 2 n eps}. *)
Lemma flat_compactness_tube_support (K : Index) p (T : C p) (A : set X)
    (r : R) :
  spt p T `<=` smooth_compact_carrier K -> A `<=` tube (spt p T) r ->
  A `<=` tube (smooth_compact_carrier K) r.
Proof.
move=> hTK hA x hx.
exact: (euclidean_closed_support_tube_mono hTK (lexx r)) (hA x hx).
Qed.

(** Source for [flat_compactness_deformation_data]: Federer 4.2.17,
    p. 415, "For each member T of the set in (1) we apply 4.2.9 and infer
    P in Phi_1, ... T = f_# T = f_# P + f_# Q + df_# S": for compact K
    and 0 < eps <= 1 there are finitely many normal currents Y_j and a
    constant B such that each T in N_(m,K)(R^n) with N(T) <= c is
    sum_j a_j Y_j + Q + dS with |a_j| <= B, the supports in
    {x : dist(x, K) <= 2 n eps}, M(Q), M(S) <= gamma eps c, and P, Q, S
    integral if T is integral (4.2.9, p. 406). *)
Lemma flat_compactness_deformation_data m (K : Index) (c eps : R) :
  0 < eps -> eps <= 1 ->
  exists q (Yc : 'I_q -> C m) (B : R),
    (forall j, normal m (Yc j)) /\
    forall T : C m, Normal m K T -> (N m T <= c%:E)%E ->
    exists (a : 'I_q -> R) (Q : C m) (S : C m.+1),
      [/\ T = \sum_j a j *: Yc j + Q + bd m S,
        (forall j, `|a j| <= B),
        [/\ normal m (\sum_j a j *: Yc j), normal m Q & normal m.+1 S] /\
        [/\ spt m (\sum_j a j *: Yc j) `<=`
              tube (smooth_compact_carrier K) (2 * n%:R * eps),
            spt m Q `<=` tube (smooth_compact_carrier K) (2 * n%:R * eps) &
            spt m.+1 S `<=` tube (smooth_compact_carrier K) (2 * n%:R * eps)],
        (M m Q <= (g m * (eps * c))%:E)%E /\
          (M m.+1 S <= (g m * (eps * c))%:E)%E &
        (Integral m K T -> [/\ integral m (\sum_j a j *: Yc j),
          integral m Q & integral m.+1 S])].
Proof.
move=> heps heps1.
pose D := @current_compact_closed_tube_index R n Full K
  (2 * n%:R * eps) (fun _ _ => Logic.I).
have hg m' : 0 <= g m' := flat_compactness_constant_ge0 m'.
have h0 p : spt p (0 : C p) `<=` set0.
  exact: (current_support_zero_subset (smooth_compact_empty hNX Full)).
case: m => [|j].
- have [q [Yc [hYN hspan]]] := @flat_compactness_point_span R h2 n D eps heps.
  exists q, Yc, c; split=> // T [hTN hTK] hNT.
  have [P [Q [S hc]]] := @federer_4_2_9 R h2 n 0 hFull T eps hTN heps.
  case: hc => [[hP hQ hS] hdec [hmP hQ0 hmS] hsPS [hskP _] hint _].
  have hPD : spt 0 P `<=` smooth_compact_carrier D.
    apply: (flat_compactness_tube_support hTK)=> x hx.
    by apply: hsPS; left.
  have [a [hPa hab]] := hspan P hP hskP hPD.
  have [eT hT0] := mreal 0 T hTN.
  have [eS hS0] := mreal 1 S hS.
  have [eP hP0] := mreal 0 P hP.
  have hTc : fine (M 0 T) <= c.
    have eN : N 0 T = M 0 T by [].
    by move: hNT; rewrite eN eT lee_fin.
  have hc0 : 0 <= c := le_trans hT0 hTc.
  exists a, Q, S; rewrite -hPa; split.
  + exact: hdec.
  + move=> i; have := hab i; rewrite eP lee_fin=> hi.
    apply: (le_trans hi); apply: (le_trans _ hTc).
    by move: hmP; rewrite eP eT lee_fin.
  + split; first by split.
    split.
    * by move=> x hx; apply: hPD.
    * by rewrite hQ0=> x /h0.
    * apply: (flat_compactness_tube_support hTK)=> x hx.
      by apply: hsPS; right.
  + have hge0 : 0 <= g 0%N * eps := mulr_ge0 (hg 0%N) (ltW heps).
    split.
      have -> : M 0 Q = 0%:E by rewrite hQ0 current_mass_zero.
      by rewrite lee_fin mulrA; exact: mulr_ge0 hge0 hc0.
    rewrite eS lee_fin.
    rewrite eS eT in hmS.
    apply: le_trans (polyhedral_filling_scaled_zero heps hmS) _.
    exact: (ler_wpM2l (hg 0%N) (ler_wpM2l (ltW heps) hTc)).
  + move=> hTI.
    have [hPI hQI hSI] := hint (ex_intro _ K hTI).
    by split=> //; exact: integral_polyhedral_current_is_integral.
- have [q [Yc [hYN hspan]]] := @flat_compactness_dilated_span R h2 j n D eps
    heps.
  exists q, Yc, (eps^-1 ^+ j.+1 * (g j.+1 * c)); split=> // T [hTN hTK] hNT.
  have [P [Q [S hc]]] := @federer_4_2_9 R h2 n j.+1 hFull T eps hTN heps.
  case: hc => [[hP hQ hS] hdec [hmP _ hmQ hmS] [hsPS hsQ] [hskP hskB _]
    hint _ _ _].
  have hB := @normal_current_boundary R h2 n Full hFull j T hTN.
  have hBT : spt j (bd j T) `<=` smooth_compact_carrier K.
    by move=> x /current_boundary_support_subset /hTK.
  have hPD : spt j.+1 P `<=` smooth_compact_carrier D.
    apply: (flat_compactness_tube_support hTK)=> x hx.
    by apply: hsPS; left.
  have [a [hPa hab]] := hspan P hP hskP hskB hPD.
  have [eT hT0] := mreal j.+1 T hTN.
  have [eB hB0] := mreal j (bd j T) hB.
  have [eP hP0] := mreal j.+1 P hP.
  have [eQ hQ0] := mreal j.+1 Q hQ.
  have [eS hS0] := mreal j.+2 S hS.
  have hTBc : fine (M j.+1 T) + fine (M j (bd j T)) <= c.
    have eN : N j.+1 T = (M j.+1 T + M j (bd j T))%E by [].
    by move: hNT; rewrite eN eT eB -EFinD lee_fin.
  rewrite eP eT eB in hmP; rewrite eQ eB in hmQ; rewrite eS eT in hmS.
  have hPc := polyhedral_filling_scaled_bound heps hmP.
  have hQc := polyhedral_filling_scaled_part heps hmQ.
  have hSc := polyhedral_filling_scaled_part heps hmS.
  have hgj := hg j.+1.
  have hge : 0 <= g j.+1 * eps := mulr_ge0 hgj (ltW heps).
  have hbe : eps * fine (M j (bd j T)) <= fine (M j (bd j T)) :=
    ler_piMl hB0 heps1.
  have hTc : fine (M j.+1 T) <= c.
    by apply: le_trans _ hTBc; rewrite lerDl.
  have hBc : fine (M j (bd j T)) <= c.
    by apply: le_trans _ hTBc; rewrite lerDr.
  have hinv : 0 <= eps^-1 by rewrite invr_ge0 ltW.
  exists a, Q, S; rewrite -hPa; split.
  + exact: hdec.
  + move=> i; have := hab i; rewrite eP -EFinM lee_fin=> hi.
    apply: le_trans hi _; apply: ler_wpM2l; first exact: exprn_ge0 hinv.
    apply: le_trans hPc _; apply: (ler_wpM2l hgj).
    by apply: le_trans _ hTBc; rewrite lerD2l.
  + split; first by split.
    split.
    * by move=> x hx; apply: hPD.
    * apply: (flat_compactness_tube_support hBT)=> x hx.
      by apply: hsQ; right.
    * apply: (flat_compactness_tube_support hTK)=> x hx.
      by apply: hsPS; right.
  + split.
      rewrite eQ lee_fin; apply: le_trans hQc _.
      exact: (ler_wpM2l hgj (ler_wpM2l (ltW heps) hBc)).
    rewrite eS lee_fin; apply: le_trans hSc _.
    exact: (ler_wpM2l hgj (ler_wpM2l (ltW heps) hTc)).
  + move=> hTI.
    have [hPI hQI hSI] := hint (ex_intro _ K hTI).
    by split=> //; exact: integral_polyhedral_current_is_integral.
Qed.

End FlatCompactnessDeformation.
