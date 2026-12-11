(** Federer (1969), 4.2.23, p. 419: the two applications of 4.2.9 in
    the proof of the preliminary estimate G(X) <= gamma F_C(X),
    gamma = 4 n^(2m+4), and the display
      M(R1) + M(R2) <= gamma (1 + eps gamma) [F_C(X) + eps N(X)].
    The currents are those of the whole space R^n.  The display follows
    from the exact constants 2 n^(2m+2) and 2 n^(2m+4) of 4.2.9 in
    degrees m and m + 1; the intermediate bounds printed on p. 419,
    which use gamma for both, give only the factor 1 + 2 eps gamma. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal ereal topology lra ring zify.
From Federer Require Import Hom Bilinear RealNormUP NormMetric
  NormDifferentialUP InnerNorm InnerNormInequalities HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  SmoothCompactSet CurrentSpaces CurrentBoundary CurrentBoundarySquared
  CurrentBoundarySupport CurrentMassSealed CurrentMassBasic
  CurrentMassFiniteAlgebra CurrentSupportGeometry CurrentSupportLinearUnion
  CurrentFlatNorm CurrentSliceFlatLength AdmissibleDeformationLimit
  NormalCurrentsUP NormalCurrentLinear NormalCurrentBoundary
  IntegralCurrentInclusions PolyhedralCurrentAlgebra PolyhedralCurrentUnion
  PolyhedralCurrentBoundary PolyhedralNormal EuclideanClosedSupportTube
  DeformationTheoremStatement DeformationTheoremPolyhedral
  NormalMassPolyhedralInfimum.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalMassPolyhedralArithmetic.
Variable R : realType.

(** Source for [polyhedral_filling_scaled_bound]: Federer 4.2.23, p. 419,
    "apply 4.2.9 with T = X - dN and small eps to express X - dN =
    R_1 + dS_1 where ... M(R_1) <= gamma[M(X - dN) + eps M(dX)]"; the
    first estimate of 4.2.9(2), p. 406, "M(P)/eps^m <= gamma
    [M(T)/eps^m + M(dT)/eps^(m-1)]", multiplied by eps^m. *)
Lemma polyhedral_filling_scaled_bound (c e x y z : R) (k : nat) : 0 < e ->
  (x%:E * ((e ^+ k.+1)^-1)%:E <=
    c%:E * (y%:E * ((e ^+ k.+1)^-1)%:E + z%:E * ((e ^+ k)^-1)%:E))%E ->
  x <= c * (y + e * z).
Proof.
move=> he; rewrite -!EFinM lee_fin => h.
have hk : 0 < (e ^+ k.+1)^-1 by rewrite invr_gt0 exprn_gt0.
have hid : (e ^+ k)^-1 = e * (e ^+ k.+1)^-1.
  by rewrite exprS invfM mulrA mulfV ?gt_eqF // mul1r.
rewrite hid mulrA -mulrDl mulrA ler_pM2r // in h.
by rewrite (mulrC e z).
Qed.

(** Source for [polyhedral_filling_scaled_part]: Federer 4.2.9(2),
    p. 406, "M(Q)/eps^m <= gamma M(dT)/eps^(m-1)" and "M(S)/eps^(m+1)
    <= gamma M(T)/eps^m", multiplied by eps^m and eps^(m+1); used for
    "M(S_1) <= eps gamma M(X - dN)" in 4.2.23, p. 419. *)
Lemma polyhedral_filling_scaled_part (c e x z : R) (k : nat) : 0 < e ->
  (x%:E * ((e ^+ k.+1)^-1)%:E <= c%:E * (z%:E * ((e ^+ k)^-1)%:E))%E ->
  x <= c * (e * z).
Proof.
move=> he; rewrite -!EFinM lee_fin => h.
have hk : 0 < (e ^+ k.+1)^-1 by rewrite invr_gt0 exprn_gt0.
have hid : (e ^+ k)^-1 = e * (e ^+ k.+1)^-1.
  by rewrite exprS invfM mulrA mulfV ?gt_eqF // mul1r.
rewrite hid !mulrA ler_pM2r // in h.
by rewrite (mulrC e z) mulrA.
Qed.

(** Source for [polyhedral_filling_scaled_zero]: Federer 4.2.9(3),
    p. 406, "In case m = 0, M(P) <= M(T), Q = 0, M(S)/eps <=
    gamma M(T)", the last bound multiplied by eps; used in 4.2.23,
    p. 419, "M(S_1) <= eps gamma M(X - dN)" when m = 0. *)
Lemma polyhedral_filling_scaled_zero (c e x y : R) : 0 < e ->
  (x%:E * (e^-1)%:E <= c%:E * y%:E)%E -> x <= c * (e * y).
Proof.
move=> he; rewrite -!EFinM lee_fin => h.
have h' := ler_wpM2r (ltW he) h.
rewrite mulfVK ?gt_eqF // in h'.
by rewrite (mulrC e y) mulrA.
Qed.

(** Source for [polyhedral_filling_display_arithmetic]: Federer 4.2.23,
    p. 419, "hence infer X = R_1 + d(N + S_1) = R_1 + dR_2 with
    M(R_1) + M(R_2) <= gamma(1 + eps gamma)[F_C(X) + eps N(X)]";
    here A = M(X - dN), B = M(N), a = M(X), nz = N(X), r1 = M(R_1),
    s1 = M(S_1), r2 = M(R_2), t2 = M(N + S_1), d2 = M(X - R_1), and
    g0, g1 are the constants of 4.2.9 in degrees m and m + 1. *)
Lemma polyhedral_filling_display_arithmetic
    (g0 g1 c e A B a nz r1 s1 r2 t2 d2 : R) :
  0 <= e -> 0 <= A -> 0 <= B -> 0 <= a -> a <= nz -> 0 <= c ->
  2 * g0 <= c -> 2 * g1 <= c -> 0 <= t2 -> 0 <= d2 ->
  r1 <= g0 * (A + 2 * e * (nz - a)) -> s1 <= g0 * (e * A) ->
  t2 <= B + s1 -> d2 <= a + r1 -> r2 <= g1 * (t2 + 2 * e * d2) ->
  r1 + r2 <= c * (1 + e * c) * ((A + B) + e * nz).
Proof.
move=> he hA hB ha hanz hc hg0 hg1 ht2 hd2 h1 h2 h3 h4 h5.
have hen : 0 <= e * (nz - a) by apply: mulr_ge0; lra.
have hX1 : 0 <= A + 2 * e * (nz - a) by lra.
have heA : 0 <= e * A by apply: mulr_ge0.
have hed : 0 <= e * d2 by apply: mulr_ge0.
have hX2 : 0 <= t2 + 2 * e * d2 by lra.
have q1 := ler_wpM2r hX1 hg0.
have q2 := ler_wpM2r heA hg0.
have q3 := ler_wpM2r hX2 hg1.
have hr1 : 2 * r1 <= c * (A + 2 * e * (nz - a)) by lra.
have hs1 : 2 * s1 <= c * (e * A) by lra.
have hr2 : 2 * r2 <= c * (t2 + 2 * e * d2) by lra.
have hce : 0 <= c * e by apply: mulr_ge0.
have p1 := ler_wpM2l hc h3.
have p2 := ler_wpM2l hce h4.
have p3 := ler_wpM2l hc hs1.
have p4 := ler_wpM2l hce hr1.
have k1 : 0 <= c * A by apply: mulr_ge0.
have k2 : 0 <= c * B by apply: mulr_ge0.
have k3 : 0 <= c * c * e * A by repeat apply: mulr_ge0.
have k4 : 0 <= c * c * e * B by repeat apply: mulr_ge0.
have k5 : 0 <= c * c * e * e * a by repeat apply: mulr_ge0.
lra.
Qed.

(** Source for [polyhedral_filling_zmod_boundary]: Federer 4.2.23,
    p. 419, "note that d(N + S_1) = X - R_1", from "X - dN = R_1 + dS_1";
    the additive identity behind that equation. *)
Lemma polyhedral_filling_zmod_boundary (V : zmodType) (z b r s : V) :
  z - b = r + s -> b + s = z - r.
Proof.
move=> h.
have -> : s = z - b - r by rewrite h addrC addKr.
by rewrite addrA (addrC b) subrK.
Qed.
End NormalMassPolyhedralArithmetic.

Section NormalMassPolyhedralDeformation.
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
Local Notation Mr p T := (fine (@CurrentMass.value R h2 n p Full hU T)).
Local Notation NM p := (@current_normal_mass R h2 n Full hU p).
Local Notation bd p := (@current_boundary R h2 n p Full hU).
Local Notation spt p := (@current_support R h2 n Full hU p).
Local Notation F p K := (@current_flat_norm R h2 n p Full hU K).
Local Notation normal p := (@is_normal_current R h2 n Full hU p).
Local Notation polyhedral p := (@is_polyhedral_current R h2 n p Full hU).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation tube := (@euclidean_closed_support_tube R n).
Local Notation g := (deformation_theorem_constant R n).

(** Source for [polyhedral_filling_constant]: Federer 4.2.23, p. 419,
    "we will first show that G(X) <= gamma F_C(X) with
    gamma = 4n^(2m+4)". *)
Definition polyhedral_filling_constant (m : nat) : R :=
  4 * n%:R ^+ (2 * m + 4).

(** Source for [polyhedral_filling_constant_double]: Federer 4.2.23,
    p. 419, "gamma = 4n^(2m+4)", twice the constant "gamma = 2n^(2m+2)"
    of 4.2.9, p. 406, in degree m + 1, used in "apply 4.2.9 with
    T = N + S_1". *)
Lemma polyhedral_filling_constant_double m :
  polyhedral_filling_constant m = 2 * g m.+1.
Proof.
rewrite /polyhedral_filling_constant /deformation_theorem_constant.
have -> : (2 * m.+1 + 2 = 2 * m + 4)%N by lia.
ring.
Qed.

(** Source for [polyhedral_filling_constant_ge0]: Federer 4.2.23,
    p. 419, "gamma = 4n^(2m+4)". *)
Lemma polyhedral_filling_constant_ge0 m : 0 <= polyhedral_filling_constant m.
Proof.
rewrite /polyhedral_filling_constant.
by apply: mulr_ge0; [lra | apply: exprn_ge0; exact: ler0n].
Qed.

(** Source for [polyhedral_filling_constant_ge]: Federer 4.2.23, p. 419,
    "gamma = 4n^(2m+4)" majorises twice the constant "gamma = 2n^(2m+2)"
    of 4.2.9, p. 406, in degree m, used in "apply 4.2.9 with
    T = X - dN"; this needs n > 0. *)
Lemma polyhedral_filling_constant_ge m : (0 < n)%N ->
  2 * g m <= polyhedral_filling_constant m.
Proof.
move=> hn.
have hn1 : 1 <= n%:R :> R by rewrite ler1n.
have hle : (2 * m + 2 <= 2 * m + 4)%N by rewrite leq_add2l.
have := ler_weXn2l hn1 hle.
rewrite /polyhedral_filling_constant /deformation_theorem_constant; lra.
Qed.

(** Source for [polyhedral_filling_boundary_polyhedral]: Federer 4.2.23,
    p. 419, "note that d(X - dN) = dX in P_(m-1)(R^n)": the boundary of
    a polyhedral chain is a polyhedral chain (4.1.22, p. 379). *)
Lemma polyhedral_filling_boundary_polyhedral j (T : C j.+1) :
  polyhedral j.+1 T -> polyhedral j (bd j T).
Proof.
move=> [K hK]; exists K.
exact: (@real_polyhedral_current_boundary_supported R h2 n j Full hU K T hK).
Qed.

(** Source for [polyhedral_filling_fine_triangle]: Federer 4.2.23,
    p. 419, "M(R_2) <= gamma[M(N + S_1) + eps M(X - R_1)]", where
    M(N + S_1) <= M(N) + M(S_1) for the normal currents N, S_1. *)
Lemma polyhedral_filling_fine_triangle p (A B : C p) :
  normal p A -> normal p B -> Mr p (A + B) <= Mr p A + Mr p B.
Proof.
move=> hA hB.
have hAB : normal p (A + B).
  have := @normal_current_linear R h2 n Full hU p 1 A B hA hB.
  by rewrite scale1r.
have h := @admissible_mass_triangle R h2 n p Full hU A B.
rewrite (normal_current_mass_real hA).1 (normal_current_mass_real hB).1
  (normal_current_mass_real hAB).1 -EFinD lee_fin in h.
exact: h.
Qed.

(** Source for [polyhedral_filling_fine_difference]: Federer 4.2.23,
    p. 419, "M(R_2) <= gamma[M(N + S_1) + eps M(X - R_1)]", where
    M(X - R_1) <= M(X) + M(R_1) for the normal currents X, R_1. *)
Lemma polyhedral_filling_fine_difference p (A B : C p) :
  normal p A -> normal p B -> Mr p (A - B) <= Mr p A + Mr p B.
Proof.
move=> hA hB.
have hNB : normal p (- B).
  have := @normal_current_linear R h2 n Full hU p (-1) B 0 hB
    (@normal_current_zero R h2 n Full hU p).
  by rewrite addr0 scaleN1r.
have := polyhedral_filling_fine_triangle hA hNB.
by rewrite (@current_mass_negate R h2 n p Full hU B).
Qed.

(** Source for [polyhedral_filling_normal_mass_fine]: Federer 4.1.7,
    p. 358, "N(T) = M(T) + M(dT)", for the normal mass N(X) in the
    display "M(R_1) + M(R_2) <= gamma(1 + eps gamma)[F_C(X) +
    eps N(X)]" of 4.2.23, p. 419. *)
Lemma polyhedral_filling_normal_mass_fine j (T : C j.+1) :
  normal j.+1 T -> fine (NM j.+1 T) = Mr j.+1 T + Mr j (bd j T).
Proof.
move=> hT; have hB := @normal_current_boundary R h2 n Full hU j T hT.
have -> : NM j.+1 T = (M j.+1 T + M j (bd j T))%E by [].
rewrite (normal_current_mass_real hT).1 (normal_current_mass_real hB).1.
by rewrite -EFinD /=.
Qed.

(** Source for [polyhedral_filling_normal_mass_real]: Federer 4.1.7,
    p. 358, "N(T) = M(T) + M(dT)" ("N(T) = M(T) if m = 0"), finite for
    normal currents; used for "F_C(X) + eps N(X)" in 4.2.23, p. 419. *)
Lemma polyhedral_filling_normal_mass_real p (T : C p) : normal p T ->
  NM p T = (fine (NM p T))%:E /\ Mr p T <= fine (NM p T).
Proof.
case: p T => [|j] T hT.
  have -> : NM 0 T = M 0 T by [].
  by split; [exact: (normal_current_mass_real hT).1 | exact: lexx].
have hB := @normal_current_boundary R h2 n Full hU j T hT.
rewrite polyhedral_filling_normal_mass_fine //.
have -> : NM j.+1 T = (M j.+1 T + M j (bd j T))%E by [].
split; last by rewrite lerDl; exact: (normal_current_mass_real hB).2.
by rewrite EFinD -(normal_current_mass_real hT).1
  -(normal_current_mass_real hB).1.
Qed.

(** Source for [polyhedral_filling_positive_step]: Federer 4.2.9, p. 406,
    (1) "T = P + Q + dS", (2) in case m > 0, (4) "spt P u spt S c
    {x : dist(x, spt T) <= 2n eps}; spt dP u spt Q c {x : dist(x,
    spt dT) <= 2n eps}", (5) "P is a polyhedral chain" and (8) "If dT is
    a (integral) polyhedral chain, so is Q", combined as in 4.2.23,
    p. 419, "to express X - dN = R_1 + dS_1 where R_1 in P_m(R^n)"
    (R = P + Q). *)
Lemma polyhedral_filling_positive_step j (T : C j.+1) (eps : R) :
  normal j.+1 T -> polyhedral j (bd j T) -> 0 < eps ->
  exists (Rr : C j.+1) (S : C j.+2),
    [/\ polyhedral j.+1 Rr /\ normal j.+2 S, T = Rr + bd j.+1 S,
      spt j.+1 Rr `|` spt j.+2 S `<=` tube (spt j.+1 T) (2 * n%:R * eps),
      Mr j.+1 Rr <= g j.+1 * (Mr j.+1 T + 2 * eps * Mr j (bd j T)) &
      Mr j.+2 S <= g j.+1 * (eps * Mr j.+1 T)].
Proof.
move=> hT hbT heps.
have [P [Q [S hc]]] := @federer_4_2_9 R h2 n j.+1 hU T eps hT heps.
case: hc => [[hP hQ hS] hdec [hmP _ hmQ hmS] [hsPS hsQ] [_ _ hpP] _ _
  [hpQ _] _].
have hB := @normal_current_boundary R h2 n Full hU j T hT.
exists (P + Q), S; split.
- split=> //.
  have := @polyhedral_union_linear_combination R h2 n j.+1 Full hU 1 P Q
    hpP (hpQ hbT).
  by rewrite scale1r.
- by rewrite hdec.
- move=> x [hx|hx]; last by apply: hsPS; right.
  have := @current_support_linear_union R h2 n j.+1 Full hU 1 P Q x.
  rewrite scale1r => /(_ hx) [hxP|hxQ]; first by apply: hsPS; left.
  have hsub := @current_boundary_support_subset R h2 n j Full hU T.
  apply: (@euclidean_closed_support_tube_mono R n _ _ _ _ hsub (lexx _)).
  by apply: hsQ; right.
- have eT := (normal_current_mass_real hT).1.
  have eB := (normal_current_mass_real hB).1.
  rewrite (normal_current_mass_real hP).1 eT eB in hmP.
  rewrite (normal_current_mass_real hQ).1 eB in hmQ.
  have hP' := polyhedral_filling_scaled_bound heps hmP.
  have hQ' := polyhedral_filling_scaled_part heps hmQ.
  have hPQ := polyhedral_filling_fine_triangle hP hQ.
  lra.
- rewrite (normal_current_mass_real hS).1 (normal_current_mass_real hT).1
    in hmS.
  exact: polyhedral_filling_scaled_part heps hmS.
Qed.

(** Source for [polyhedral_filling_zero_step]: Federer 4.2.9, p. 406,
    (1) "T = P + Q + dS", (3) "In case m = 0, M(P) <= M(T), Q = 0,
    M(S)/eps <= gamma M(T)", (4) "spt P u spt S c {x : dist(x, spt T)
    <= 2n eps}" and (5) "P is a polyhedral chain", used in 4.2.23,
    p. 419, "apply 4.2.9 with T = X - dN" when m = 0. *)
Lemma polyhedral_filling_zero_step (T : C 0) (eps : R) :
  normal 0 T -> 0 < eps ->
  exists (Rr : C 0) (S : C 1),
    [/\ polyhedral 0 Rr /\ normal 1 S, T = Rr + bd 0 S,
      spt 0 Rr `|` spt 1 S `<=` tube (spt 0 T) (2 * n%:R * eps),
      Mr 0 Rr <= Mr 0 T & Mr 1 S <= g 0 * (eps * Mr 0 T)].
Proof.
move=> hT heps.
have [P [Q [S hc]]] := @federer_4_2_9 R h2 n 0 hU T eps hT heps.
case: hc => [[hP _ hS] hdec [hmP hQ0 hmS] hsPS [_ hpP] _ _].
exists P, S; split.
- by split.
- by rewrite hdec hQ0 addr0.
- exact: hsPS.
- rewrite (normal_current_mass_real hP).1 (normal_current_mass_real hT).1
    lee_fin in hmP.
  exact: hmP.
- rewrite (normal_current_mass_real hS).1 (normal_current_mass_real hT).1
    in hmS.
  exact: polyhedral_filling_scaled_zero heps hmS.
Qed.

(** Source for [polyhedral_filling_first_step]: Federer 4.2.23, p. 419,
    "note that d(X - dN) = dX in P_(m-1)(R^n) or m = 0, apply 4.2.9 with
    T = X - dN and small eps to express X - dN = R_1 + dS_1 where
    R_1 in P_m(R^n), S_1 in N_(m+1)(R^n), spt R_1 u spt S_1 c V,
    M(R_1) <= gamma[M(X - dN) + eps M(dX)], M(S_1) <= eps gamma
    M(X - dN)", with the constant of 4.2.9 in degree m; M(dX) is
    N(X) - M(X) (zero if m = 0, 4.1.7, p. 358). *)
Lemma polyhedral_filling_first_step m (Z : C m) (N : C m.+1) (eps : R) :
  (0 < n)%N -> 0 < eps -> polyhedral m Z -> normal m.+1 N ->
  exists (R1 : C m) (S1 : C m.+1),
    [/\ polyhedral m R1 /\ normal m.+1 S1, Z - bd m N = R1 + bd m S1,
      spt m R1 `|` spt m.+1 S1 `<=`
        tube (spt m (Z - bd m N)) (2 * n%:R * eps),
      Mr m R1 <= g m * (Mr m (Z - bd m N) +
        2 * eps * (fine (NM m Z) - Mr m Z)) &
      Mr m.+1 S1 <= g m * (eps * Mr m (Z - bd m N))].
Proof.
move=> hn heps hZ hN.
have hZn : normal m Z := real_polyhedral_union_normal hZ.
have hbN := @normal_current_boundary R h2 n Full hU m N hN.
have hT1 : normal m (Z - bd m N).
  have := @normal_current_linear R h2 n Full hU m (-1) (bd m N) Z hbN hZn.
  by rewrite scaleN1r addrC.
case: m Z N hZ hN hZn hbN hT1 => [|j] Z N hZ hN hZn hbN hT1.
  have [Rr [S [hRS hdec hsup hmR hmS]]] :=
    polyhedral_filling_zero_step hT1 heps.
  exists Rr, S; split=> //.
  have -> : fine (NM 0 Z) = Mr 0 Z by [].
  rewrite subrr mulr0 addr0.
  have hn1 : 1 <= n%:R :> R by rewrite ler1n.
  have hg : 1 <= g 0.
    have := exprn_ege1 (2 * 0 + 2)%N hn1.
    rewrite /deformation_theorem_constant; lra.
  have h0 := (normal_current_mass_real hT1).2.
  have := ler_wpM2r h0 hg; lra.
have hbZ := polyhedral_filling_boundary_polyhedral hZ.
have hbT : bd j (Z - bd j.+1 N) = bd j Z.
  by rewrite (linB (hom_linear (bd j))) current_boundary_squared subr0.
have hpT : polyhedral j (bd j (Z - bd j.+1 N)) by rewrite hbT.
have [Rr [S [hRS hdec hsup hmR hmS]]] :=
  polyhedral_filling_positive_step hT1 hpT heps.
exists Rr, S; split=> //.
rewrite polyhedral_filling_normal_mass_fine // addrAC subrr add0r -hbT.
exact: hmR.
Qed.

(** Source for [polyhedral_filling_deformation_display]: Federer 4.2.23,
    p. 419, "note that d(N + S_1) = X - R_1 in P_m(R^n), apply 4.2.9 with
    T = N + S_1 to express N + S_1 = R_2 + dS_2 where R_2 in
    P_(m+1)(R^n), S_2 in N_(m+2)(R^n), spt R_2 u spt S_2 c V, ...
    hence infer X = R_1 + d(N + S_1) = R_1 + dR_2 with M(R_1) + M(R_2)
    <= gamma(1 + eps gamma)[F_C(X) + eps N(X)]", for N in N_(m+1,C)(R^n)
    with F_C(X) = M(X - dN) + M(N) and eps so small that the closed
    4 n eps neighbourhood of C lies in V. *)
Lemma polyhedral_filling_deformation_display m (V : set X) (K : Index)
    (Z : C m) (N : C m.+1) (eps : R) :
  (0 < n)%N -> 0 < eps -> polyhedral m Z ->
  spt m Z `<=` smooth_compact_carrier K ->
  normal m.+1 N -> spt m.+1 N `<=` smooth_compact_carrier K ->
  F m K Z = (M m (Z - bd m N) + M m.+1 N)%E ->
  tube (smooth_compact_carrier K) (4 * n%:R * eps) `<=` V ->
  exists (R1 : C m) (R2 : C m.+1),
    [/\ polyhedral m R1, polyhedral m.+1 R2, spt m.+1 R2 `<=` V,
      Z = R1 + bd m R2 &
      (M m R1 + M m.+1 R2 <= (polyhedral_filling_constant m *
        (1 + eps * polyhedral_filling_constant m))%:E *
        (F m K Z + eps%:E * NM m Z))%E].
Proof.
move=> hn heps hZ hZK hN hNK hF hV.
have hZn : normal m Z := real_polyhedral_union_normal hZ.
have hbN := @normal_current_boundary R h2 n Full hU m N hN.
have hT1 : normal m (Z - bd m N).
  have := @normal_current_linear R h2 n Full hU m (-1) (bd m N) Z hbN hZn.
  by rewrite scaleN1r addrC.
have [R1 [S1 [[hR1 hS1] hdec1 hsup1 hmR1 hmS1]]] :=
  polyhedral_filling_first_step hn heps hZ hN.
have hT2 : normal m.+1 (N + S1).
  have := @normal_current_linear R h2 n Full hU m.+1 1 N S1 hN hS1.
  by rewrite scale1r.
have hbT2 : bd m (N + S1) = Z - R1.
  rewrite (linD (hom_linear (bd m))).
  exact: polyhedral_filling_zmod_boundary hdec1.
have hpT2 : polyhedral m (bd m (N + S1)).
  rewrite hbT2.
  have := @polyhedral_union_linear_combination R h2 n m Full hU (-1) R1 Z
    hR1 hZ.
  by rewrite scaleN1r addrC.
have [R2 [S2 [[hR2 hS2] hdec2 hsup2 hmR2 hmS2]]] :=
  polyhedral_filling_positive_step hT2 hpT2 heps.
exists R1, R2; split=> //.
- have h2n : 0 <= 2 * n%:R * eps by rewrite mulr_ge0 // ltW.
  have hT1K : spt m (Z - bd m N) `<=` smooth_compact_carrier K.
    move=> z hz.
    have := @current_support_linear_union R h2 n m Full hU (-1) (bd m N) Z z.
    rewrite scaleN1r addrC => /(_ hz) [hzb|hzZ]; last exact: hZK.
    apply: hNK.
    exact: (@current_boundary_support_subset R h2 n m Full hU N z hzb).
  have hT2K : spt m.+1 (N + S1) `<=`
      tube (smooth_compact_carrier K) (2 * n%:R * eps).
    move=> y hy.
    have := @current_support_linear_union R h2 n m.+1 Full hU 1 N S1 y.
    rewrite scale1r => /(_ hy) [hyN|hyS].
      exact: (@euclidean_closed_support_tube_includes R n _ _ h2n y
        (hNK y hyN)).
    apply: (@euclidean_closed_support_tube_mono R n _ _ _ _ hT1K (lexx _)).
    by apply: hsup1; right.
  move=> x hx; apply: hV.
  have h4 : 2 * n%:R * eps + 2 * n%:R * eps <= 4 * n%:R * eps by lra.
  have hKK : smooth_compact_carrier K `<=` smooth_compact_carrier K by [].
  apply: (@euclidean_closed_support_tube_mono R n _ _ _ _ hKK h4).
  apply: (@euclidean_closed_support_tube_nested R n).
  apply: (@euclidean_closed_support_tube_mono R n _ _ _ _ hT2K (lexx _)).
  by apply: hsup2; left.
- have hbR2 : bd m R2 = Z - R1.
    rewrite -hbT2 hdec2 (linD (hom_linear (bd m))).
    by rewrite current_boundary_squared addr0.
  by rewrite hbR2 subrKC.
- have hR1n := real_polyhedral_union_normal hR1.
  have hR2n := real_polyhedral_union_normal hR2.
  have [eNZ hanz] := polyhedral_filling_normal_mass_real hZn.
  rewrite (normal_current_mass_real hT1).1 (normal_current_mass_real hN).1
    -EFinD in hF.
  rewrite (normal_current_mass_real hR1n).1 (normal_current_mass_real hR2n).1
    hF eNZ -!EFinM -?EFinD -?EFinM lee_fin.
  rewrite hbT2 in hmR2.
  have ht2 := polyhedral_filling_fine_triangle hN hS1.
  have hd2 := polyhedral_filling_fine_difference hZn hR1n.
  have hA0 := (normal_current_mass_real hT1).2.
  have hB0 := (normal_current_mass_real hN).2.
  have ha0 := (normal_current_mass_real hZn).2.
  have ht20 := (normal_current_mass_real hT2).2.
  have hd20 := fine_ge0 (@current_mass_nonnegative R h2 n m Full hU (Z - R1)).
  have hc0 := polyhedral_filling_constant_ge0 m.
  have hg0c := polyhedral_filling_constant_ge m hn.
  have hg1c : 2 * g m.+1 <= polyhedral_filling_constant m.
    by rewrite polyhedral_filling_constant_double lexx.
  exact: (polyhedral_filling_display_arithmetic (ltW heps) hA0 hB0 ha0 hanz
    hc0 hg0c hg1c ht20 hd20 hmR1 hmS1 ht2 hd2 hmR2).
Qed.
End NormalMassPolyhedralDeformation.
