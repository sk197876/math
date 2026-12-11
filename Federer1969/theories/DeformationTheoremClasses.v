(** Federer (1969), 4.2.9, pp. 406-408: the classes of P, Q, S at
    eps = 1, for a translation a in A = [-1, 1]^n satisfying the
    hypotheses of p. 406 (see DeformationTheoremDecomposition.v).
    Proved here:
    - P, Q are in N_m(R^n) and S is in N_(m+1)(R^n), since
      f_{#v}T in N_m(R^k) and H_v(f, g)T in N_(m+1)(R^k) (4.2.2, p. 398);
    - (5) "hence P is a polyhedral chain": spt P c W'_m and
      spt dP c W'_(m-1) (DeformationTheoremSupport.v), and 4.2.5
      (DeformationTheoremCube.v);
    - (6) if T is integral, then P is integral polyhedral and Q, S are
      integral, "with the help of 4.2.5", p. 407: rectifiability is
      preserved by f_{#v} and H_v(f, g) (4.2.2, p. 398), and
        dP = (sigma_(m-1) o tau_a)#w dT,  dQ = dT - dP,  dS = T - P - Q;
    - (7) if dT is rectifiable, then Q is integral, by the same formula
      for dQ.
    In case m = 0 (p. 408), P = (sigma_0 o tau_a)#v T is normal and
    polyhedral, and integral polyhedral when T is integral; then
    dS = T - P and S is integral. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet TopologicalGroupUP CurrentSpaces
  CurrentBoundary CurrentBoundarySquared NormalCurrentsUP
  NormalCurrentLinear IntegralCurrentClassesUP IntegralCurrentUnionGroups
  IntegralCurrentMonotone PolyhedralCurrentAlgebra PolyhedralCurrentUnion
  EuclideanClosedSupportTube CubicalSkeleton CubicalRetraction
  CubicalRetractionSymmetry
  AdmissibleDeformationUP AdmissibleDeformationCurrentFacts
  AdmissibleDeformationEndpoints DeformationTheoremWeight
  DeformationTheoremAdmissible DeformationTheoremDecomposition
  DeformationTheoremSupport DeformationTheoremCube.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [deformation_zmod_solve]: supporting lemma for the
    formula dQ = dT - (sigma_(m-1) o tau_a)#w dT of Federer 4.2.9,
    p. 407: in every abelian group, x = p + q and p = y imply
    q = x - y. *)
Lemma deformation_zmod_solve (V : zmodType) (x p q y : V) :
  x = p + q -> p = y -> q = x - y.
Proof. by move=> -> ->; rewrite addrC addKr. Qed.

(** Source for [deformation_zmod_rest]: supporting lemma for the
    formula dS = T - P - Q, from T = P + Q + dS (Federer 4.2.9(1),
    p. 406): in every abelian group, t = p + q + b implies
    b = t - (p + q). *)
Lemma deformation_zmod_rest (V : zmodType) (t p q b : V) :
  t = p + q + b -> b = t - (p + q).
Proof. by move=> ->; rewrite addrC addKr. Qed.

(** Source for [deformation_zmod_diff]: supporting lemma for the
    formula dS = T - P, from T = P + dS (Federer 4.2.9(1), p. 406, case
    m = 0, p. 408): in every abelian group, t = p + b implies
    b = t - p. *)
Lemma deformation_zmod_diff (V : zmodType) (t p b : V) :
  t = p + b -> b = t - p.
Proof. by move=> ->; rewrite addrC addKr. Qed.

Section DeformationTheoremClasses.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation bd j T := (@current_boundary R h2 n j Full hFull T).
Local Notation spt p T := (@current_support R h2 n Full hFull p T).
Local Notation normal p T := (@is_normal_current R h2 n Full hFull p T).
Local Notation rect p T := (@is_rectifiable_current R h2 n Full hFull p T).
Local Notation integral p T := (@is_integral_current R h2 n Full hFull p T).
Local Notation polyhedral p T := (@is_polyhedral_current R h2 n p Full hFull T).
Local Notation integral_polyhedral p T :=
  (@is_integral_polyhedral_current R h2 n p Full hFull T).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation v := (@deformation_weight R n).
Local Notation hv k a := (@deformation_weight_admissible R n k a).
Implicit Types (a : X) (i j k p : nat).

(** Source for [deformation_sum_class]: supporting lemma for
    S = sum_(i=m)^n S_i and Q = sum_(i=m-1)^n Q_i of Federer 4.2.9,
    p. 407: a class of currents containing 0 and closed under addition
    contains every sum of its members. *)
Lemma deformation_sum_class p (K : C p -> Prop) k N (F : nat -> C p) :
  K 0 -> (forall A B, K A -> K B -> K (A + B)) ->
  (forall i, (k <= i < N)%N -> K (F i)) -> K (\sum_(k <= i < N) F i).
Proof.
move=> h0 hadd hF; rewrite big_nat_cond.
by apply: (big_ind K)=> // i /andP [hi _]; exact: hF.
Qed.

(** Source for [deformation_normal_add]: N_p(R^n) is closed under
    addition, Federer 4.1.7, p. 358; supporting lemma for 4.2.9,
    p. 406. *)
Lemma deformation_normal_add p (A B : C p) :
  normal p A -> normal p B -> normal p (A + B).
Proof. by move=> hA hB; have := normal_current_linear 1 hA hB; rewrite scale1r.
Qed.

(** Source for [deformation_normal_sub]: N_p(R^n) is closed under
    subtraction, Federer 4.1.7, p. 358; supporting lemma for
    P = [(sigma_m o tau_a)#v T] - Q_(m-1) in 4.2.9, p. 407. *)
Lemma deformation_normal_sub p (A B : C p) :
  normal p A -> normal p B -> normal p (A - B).
Proof.
move=> hA hB; have := normal_current_linear (-1) hB hA.
by rewrite scaleN1r addrC.
Qed.

(** Source for [deformation_rect_add]: R_p(R^n) is an additive group,
    Federer 4.1.24, pp. 380-381; supporting lemma for 4.2.9(6), (7),
    p. 406. *)
Lemma deformation_rect_add p (A B : C p) :
  rect p A -> rect p B -> rect p (A + B).
Proof.
move=> hA hB.
have hG := @rectifiable_current_union_subgroup R h2 n p Full hFull.
exact: subgroup_mul hG _ _ hA hB.
Qed.

(** Source for [deformation_rect_sub]: R_p(R^n) is an additive group,
    Federer 4.1.24, pp. 380-381; supporting lemma for 4.2.9(6), (7),
    p. 406. *)
Lemma deformation_rect_sub p (A B : C p) :
  rect p A -> rect p B -> rect p (A - B).
Proof.
move=> hA hB.
have hG := @rectifiable_current_union_subgroup R h2 n p Full hFull.
have hBm : rect p (- B) by exact: subgroup_inv hG _ hB.
exact: subgroup_mul hG _ _ hA hBm.
Qed.

(** Source for [deformation_integral_of_rectifiable]: T is in
    I_(j+1)(R^n) whenever T and dT are rectifiable, Federer 4.1.24,
    p. 381 (I_(m,K) = R_(m,K) n {T : dT in R_(m-1,K)} with a common
    compact K, here the union of the two indices); supporting lemma for
    4.2.9(6), (7), p. 406. *)
Lemma deformation_integral_of_rectifiable j (T : C j.+1) :
  rect j.+1 T -> rect j (bd j T) -> integral j.+1 T.
Proof.
move=> [K hK] [L hL]; exists (smooth_compact_union K L); split.
  exact: (@rectifiable_current_compact_monotone R h2 n Full hFull K
    (smooth_compact_union K L) (fun x hx => or_introl hx) j.+1 T hK).
exact: (@rectifiable_current_compact_monotone R h2 n Full hFull L
  (smooth_compact_union K L) (fun x hx => or_intror hx) j (bd j T) hL).
Qed.

Hypothesis hn : (0 < n)%N.
Local Notation hg k i a hkn hki hin :=
  (@deformation_map_admissible R n k i a hn hkn hki hin).

(** Source for [deformation_push_normal]: (g_i)#v_k T is normal,
    "f_{#u}T is in N_m(R^k)", Federer 4.2.2, p. 398, for the maps of
    4.2.9, p. 407. *)
Lemma deformation_push_normal k i a p (T : C p) : (k <= n)%N ->
  (k <= i)%N -> (i <= n.+1)%N -> is_admissible_current (v k a) T ->
  normal p (deformation_push k i a T).
Proof.
move=> hkn hki hin hT; have hf := hg k i a hkn hki hin.
rewrite (deformation_push_eq hf hT).
exact: (federer_4_2_2_normal (hv k a) hf hf hT).1.
Qed.

(** Source for [deformation_step_normal]: H_v_k(g_i, g_(i+1))T is
    normal, "H_u(f, g)T is in N_(m+1)(R^k)", Federer 4.2.2, p. 398, for
    the maps of 4.2.9, p. 407. *)
Lemma deformation_step_normal k i a p (T : C p) : (k <= n)%N ->
  (k <= i)%N -> (i <= n)%N -> is_admissible_current (v k a) T ->
  normal (1 + p) (deformation_step k i a T).
Proof.
move=> hkn hki hin hT.
have hf := hg k i a hkn hki (leqW hin).
have hg' := hg k i.+1 a hkn (leqW hki) hin.
rewrite (deformation_step_eq hf hg' hT).
exact: (federer_4_2_2_normal (hv k a) hf hg' hT).2.
Qed.

(** Source for [deformation_chain_normal]: sum_(i=k)^n
    H_v_k(g_i, g_(i+1))T is normal (S and Q of Federer 4.2.9, p. 407),
    by 4.2.2, p. 398. *)
Lemma deformation_chain_normal k a p (T : C p) : (k <= n)%N ->
  is_admissible_current (v k a) T -> normal (1 + p) (deformation_chain k a T).
Proof.
move=> hkn hT; rewrite /deformation_chain.
apply: (deformation_sum_class (K := fun A => normal (1 + p) A)).
- exact: normal_current_zero.
- exact: deformation_normal_add.
- by move=> i /andP [hki hin]; exact: deformation_step_normal hkn hki hin hT.
Qed.

(** Source for [deformation_push_rectifiable]: "If T is rectifiable, so
    is f_{#u}T", Federer 4.2.2, p. 398, for the maps of 4.2.9,
    p. 407. *)
Lemma deformation_push_rectifiable k i a p (T : C p) : (k <= n)%N ->
  (k <= i)%N -> (i <= n.+1)%N -> is_admissible_current (v k a) T ->
  rect p T -> rect p (deformation_push k i a T).
Proof.
move=> hkn hki hin hT hR; have hf := hg k i a hkn hki hin.
rewrite (deformation_push_eq hf hT).
exact: (federer_4_2_2_pushforward_rectifiable (hv k a) hf hT hR).
Qed.

(** Source for [deformation_step_rectifiable]: "If T is rectifiable, so
    are f_{#u}T and H_u(f, g)T", Federer 4.2.2, p. 398, for the maps of
    4.2.9, p. 407. *)
Lemma deformation_step_rectifiable k i a p (T : C p) : (k <= n)%N ->
  (k <= i)%N -> (i <= n)%N -> is_admissible_current (v k a) T ->
  rect p T -> rect (1 + p) (deformation_step k i a T).
Proof.
move=> hkn hki hin hT hR.
have hf := hg k i a hkn hki (leqW hin).
have hg' := hg k i.+1 a hkn (leqW hki) hin.
rewrite (deformation_step_eq hf hg' hT).
exact: (federer_4_2_2_deformation_chain_rectifiable (hv k a) hf hg' hT hR).
Qed.

(** Source for [deformation_chain_rectifiable]: sum_(i=k)^n
    H_v_k(g_i, g_(i+1))T is rectifiable when T is (S and Q of Federer
    4.2.9, p. 407), by 4.2.2, p. 398. *)
Lemma deformation_chain_rectifiable k a p (T : C p) : (k <= n)%N ->
  is_admissible_current (v k a) T -> rect p T ->
  rect (1 + p) (deformation_chain k a T).
Proof.
move=> hkn hT hR; rewrite /deformation_chain.
apply: (deformation_sum_class (K := fun A => rect (1 + p) A)).
- exact: subgroup_unit
    (@rectifiable_current_union_subgroup R h2 n (1 + p) Full hFull).
- exact: deformation_rect_add.
- move=> i /andP [hki hin].
  exact: deformation_step_rectifiable hkn hki hin hT hR.
Qed.

(** Source for [deformation_boundary_part_boundary]: "dQ = dT -
    (sigma_(m-1) o tau_a)#w dT", Federer 4.2.9, p. 407, m = j + 1, from
    T = P + Q + dS, dd = 0 and dP = (sigma_(m-1) o tau_a)#w dT. *)
Lemma deformation_boundary_part_boundary j a (T : C j.+1) : (j < n)%N ->
  is_admissible_degree_current (fun x => u j.+1 (x + a)) T ->
  is_admissible_degree_current (fun x => u j (x + a)) (bd j T) ->
  bd j (deformation_boundary_part a T) =
    bd j T - deformation_push j j a (bd j T).
Proof.
move=> hjn hTa hBa.
have hD := deformation_decomposition hn hjn hTa hBa.
have hP := deformation_skeleton_part_boundary hn hjn hTa hBa.
have hB : bd j T = bd j (deformation_skeleton_part a T) +
    bd j (deformation_boundary_part a T).
  move: hD; generalize (deformation_skeleton_part a T)
    (deformation_boundary_part a T) (deformation_homotopy_part a T).
  move=> P Q S ->.
  have hadd (A B : C j.+1) : bd j (A + B) = bd j A + bd j B.
    by rewrite linearD.
  by rewrite !hadd current_boundary_squared addr0.
exact: deformation_zmod_solve hB hP.
Qed.

(** Source for [deformation_normal_positive]: "P in N_m(R^n),
    Q in N_m(R^n), S in N_(m+1)(R^n)", Federer 4.2.9, p. 406, for
    m = j + 1 at eps = 1, by 4.2.2, p. 398. *)
Theorem deformation_normal_positive j a (T : C j.+1) : (j < n)%N ->
  is_admissible_degree_current (fun x => u j.+1 (x + a)) T ->
  is_admissible_degree_current (fun x => u j (x + a)) (bd j T) ->
  [/\ normal j.+1 (deformation_skeleton_part a T),
    normal j.+1 (deformation_boundary_part a T) &
    normal j.+2 (deformation_homotopy_part a T)].
Proof.
move=> hjn hTa hBa.
have hT := deformation_current_admissible hn hTa hBa.
have hBw := deformation_boundary_admissible hn hBa.
split.
- apply: deformation_normal_sub.
    exact: deformation_push_normal hjn (leqnn _) (leqW hjn) hT.
  exact: deformation_step_normal (ltnW hjn) (leqnn _) (ltnW hjn) hBw.
- exact: deformation_chain_normal (ltnW hjn) hBw.
- exact: deformation_chain_normal hjn hT.
Qed.

(** Source for [deformation_rectifiable_boundary_positive]: conclusion
    (7) of Federer 4.2.9, p. 406, at eps = 1: "If dT is a rectifiable
    current, then Q is an integral current"; Q is rectifiable by 4.2.2,
    p. 398, and dQ = dT - (sigma_(m-1) o tau_a)#w dT, p. 407. *)
Theorem deformation_rectifiable_boundary_positive j a (T : C j.+1) :
  (j < n)%N ->
  is_admissible_degree_current (fun x => u j.+1 (x + a)) T ->
  is_admissible_degree_current (fun x => u j (x + a)) (bd j T) ->
  rect j (bd j T) -> integral j.+1 (deformation_boundary_part a T).
Proof.
move=> hjn hTa hBa hR.
have hBw := deformation_boundary_admissible hn hBa.
apply: deformation_integral_of_rectifiable.
  exact: deformation_chain_rectifiable (ltnW hjn) hBw hR.
rewrite (deformation_boundary_part_boundary hjn hTa hBa).
apply: (deformation_rect_sub hR).
exact: deformation_push_rectifiable (ltnW hjn) (leqnn _) (leqW (ltnW hjn))
  hBw hR.
Qed.

(** Source for [deformation_polyhedral_positive]: Federer 4.2.9(5),
    p. 406, at eps = 1: spt P c W'_m and spt dP c W'_(m-1), "hence P
    is a polyhedral chain" (4.2.5, p. 402), m = j + 1. *)
Theorem deformation_polyhedral_positive j a (T : C j.+1) : (j < n)%N ->
  cubical_unit_cube a ->
  is_admissible_degree_current (fun x => u j.+1 (x + a)) T ->
  is_admissible_degree_current (fun x => u j (x + a)) (bd j T) ->
  polyhedral j.+1 (deformation_skeleton_part a T).
Proof.
move=> hjn ha hTa hBa.
have [hN _ _] := deformation_normal_positive hjn hTa hBa.
have [_ _ hS hB] := deformation_support_positive hn hjn ha hTa hBa.
exact: deformation_skeleton_polyhedral hN hS hB.
Qed.

(** Source for [deformation_integral_positive]: conclusion (6) of
    Federer 4.2.9, p. 406, at eps = 1, m = j + 1: "If T is an integral
    current, then P is an integral polyhedral chain and Q, S are
    integral currents", with the help of 4.2.5 (p. 407): P, Q, S are
    rectifiable by 4.2.2, p. 398, dP = (sigma_(m-1) o tau_a)#w dT,
    dQ = dT - dP and dS = T - P - Q. *)
Theorem deformation_integral_positive j a (T : C j.+1) : (j < n)%N ->
  cubical_unit_cube a ->
  is_admissible_degree_current (fun x => u j.+1 (x + a)) T ->
  is_admissible_degree_current (fun x => u j (x + a)) (bd j T) ->
  integral j.+1 T ->
  [/\ integral_polyhedral j.+1 (deformation_skeleton_part a T),
    integral j.+1 (deformation_boundary_part a T) &
    integral j.+2 (deformation_homotopy_part a T)].
Proof.
move=> hjn ha hTa hBa [K [hRK hBK]].
have hR : rect j.+1 T by exists K.
have hRB : rect j (bd j T) by exists K.
have hT := deformation_current_admissible hn hTa hBa.
have hBw := deformation_boundary_admissible hn hBa.
have hQ := deformation_rectifiable_boundary_positive hjn hTa hBa hRB.
have hRP : rect j.+1 (deformation_skeleton_part a T).
  apply: deformation_rect_sub.
    exact: deformation_push_rectifiable hjn (leqnn _) (leqW hjn) hT hR.
  exact: deformation_step_rectifiable (ltnW hjn) (leqnn _) (ltnW hjn) hBw hRB.
have hRQ : rect j.+1 (deformation_boundary_part a T).
  by have [L [hL _]] := hQ; exists L.
have hIP : integral j.+1 (deformation_skeleton_part a T).
  apply: deformation_integral_of_rectifiable=> //.
  rewrite (deformation_skeleton_part_boundary hn hjn hTa hBa).
  exact: deformation_push_rectifiable (ltnW hjn) (leqnn _) (leqW (ltnW hjn))
    hBw hRB.
have [_ _ hS hB] := deformation_support_positive hn hjn ha hTa hBa.
split=> //; first exact: deformation_skeleton_integral_polyhedral hIP hS hB.
apply: deformation_integral_of_rectifiable.
  exact: deformation_chain_rectifiable hjn hT hR.
rewrite (deformation_zmod_rest (deformation_decomposition hn hjn hTa hBa)).
apply: deformation_rect_sub hR _.
exact: deformation_rect_add hRP hRQ.
Qed.

(** Source for [deformation_classes_zero]: Federer 4.2.9, p. 408, case
    m = 0, at eps = 1: P = (sigma_0 o tau_a)#v T is in N_0(R^n) and is
    a polyhedral chain (spt P c W'_0, 4.2.5), S is in N_1(R^n), and if
    T is integral, then P is an integral polyhedral chain and S is an
    integral current (dS = T - P). *)
Theorem deformation_classes_zero a (T : C 0%N) : cubical_unit_cube a ->
  is_admissible_degree_current (fun x => u 0 (x + a)) T ->
  [/\ normal 0%N (deformation_skeleton_part_zero a T),
    normal 1%N (deformation_homotopy_part a T),
    polyhedral 0%N (deformation_skeleton_part_zero a T) &
    integral 0%N T ->
      integral_polyhedral 0%N (deformation_skeleton_part_zero a T) /\
      integral 1%N (deformation_homotopy_part a T)].
Proof.
move=> ha hTa.
have hT : is_admissible_current (v 0 a) T.
  exact: deformation_degree_admissible hn (leqnn _) hTa.
have hN : normal 0%N (deformation_skeleton_part_zero a T).
  exact: deformation_push_normal (leq0n n) (leqnn _) (leq0n _) hT.
have [_ hS] := deformation_support_zero hn ha hTa.
split=> //; first exact: deformation_chain_normal (leq0n n) hT.
  exact: deformation_point_polyhedral hN hS.
move=> hI; have hR : rect 0%N T by [].
have hRP : rect 0%N (deformation_skeleton_part_zero a T).
  exact: deformation_push_rectifiable (leq0n n) (leqnn _) (leq0n _) hT hR.
split; first exact: deformation_point_integral_polyhedral hRP hS.
apply: deformation_integral_of_rectifiable.
  exact: deformation_chain_rectifiable (leq0n n) hT hR.
rewrite (deformation_zmod_diff (deformation_decomposition_zero hn hTa)).
exact: deformation_rect_sub hR hRP.
Qed.
End DeformationTheoremClasses.
