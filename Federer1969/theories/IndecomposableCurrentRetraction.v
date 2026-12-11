(** Federer (1969), 4.2.25, pp. 420-421: the nearest point retraction
    onto a convex compact set K, applied to integral currents.
    Supporting file.

    The observation of p. 420 applies 4.2.10, p. 408, which gives
    fillings without control of their supports, to currents in
    I_(m,K)(R^n) with K convex; the fillings are moved into K by the
    nearest point map P of K, which retracts R^n onto K with
    Lip(P) <= 1 (4.1.16, pp. 373-374).  By 4.1.14, p. 371, and 4.1.24,
    p. 380, P_# maps I_m(R^n) into I_(m,K)(R^n), commutes with the
    boundary, does not increase M or N, and fixes the members of
    I_(m,K)(R^n).  In the decomposition procedure of p. 421 the same
    map replaces a part Q of T in I_(m,K)(R^n) by the part P_# Q,
    which lies in I_(m,K)(R^n) and has the same normal mass. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom Bilinear RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm InnerConvex
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet LipschitzUP LipschitzBasic LipschitzNeighbourhoodRetractUP
  EuclideanConvexNearestMapUP EuclideanConvexNearestMapLaws
  EuclideanConvexNearestMapOwnNorm EuclideanCompactNearestMap
  CurrentSpaces CurrentBoundary CurrentMassSealed CurrentMassBasic
  NormalCurrentsUP CurrentNormalMass FlatCurrentsUP
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  IntegralCurrentClassesUP IntegralCurrentInclusions
  IntegralCurrentUnionInclusions RectifiableNeighbourhoodRetract
  FlatCompactnessRetraction IndecomposableCurrentStatement
  IndecomposableCurrentNormalMass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IndecomposableCurrentRetraction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation bd p T := (@current_boundary R h2 n p Full hFull T).
Local Notation spt p T := (@current_support R h2 n Full hFull p T).
Local Notation N p T := (@current_normal_mass R h2 n Full hFull p T).
Local Notation integral p T := (@is_integral_current R h2 n Full hFull p T).
Local Notation Integral p K T :=
  (@is_integral_current_supported_in R h2 n Full hFull p K T).
Local Notation Rect p K T :=
  (@is_rectifiable_current_supported_in R h2 n p Full hFull K T).
Local Notation Rectifiable p T :=
  (@is_rectifiable_current R h2 n Full hFull p T).
Local Notation Flat p T := (@is_flat_current R h2 n p Full hFull T).
Local Notation Retract K :=
  (@is_metric_lipschitz_neighbourhood_retract R XT Full
    (smooth_compact_carrier K)).
Local Notation nm p T := (@indecomposable_normal_mass R h2 n p T).
Local Notation part T Q := (@indecomposable_part R h2 n _ T Q).

Variable K : Index.
Hypothesis hConvex : is_inner_convex (smooth_compact_carrier K).
Hypothesis hNonempty : smooth_compact_carrier K !=set0.
Local Notation A := (smooth_compact_carrier K).
Local Notation P := (@euclidean_compact_convex_nearest_map R n A
  (smooth_compact_is_compact K) hNonempty hConvex).
Local Notation hP := (@euclidean_compact_convex_nearest_map_laws R n A
  (smooth_compact_is_compact K) hNonempty hConvex).

(** Source for [indecomposable_convex_map_bound]: Lip(P) <= 1 for the
    nearest point map P of the convex set K, Federer 4.1.16, p. 373. *)
Lemma indecomposable_convex_map_bound :
  @is_metric_lipschitz_bound R XT XT setT P 1.
Proof.
exact: (@euclidean_convex_nearest_map_own_norm_bound R n A P hP hConvex).
Qed.

(** Source for [indecomposable_convex_map_local]: P is locally
    Lipschitzian, as required for P_# in 4.1.14, p. 371. *)
Lemma indecomposable_convex_map_local :
  @is_locally_metric_lipschitz R XT XT Full P.
Proof.
exact: metric_lipschitz_is_local
  (metric_lipschitz_of_bound indecomposable_convex_map_bound).
Qed.

(** Source for [indecomposable_convex_retract]: a nonempty compact
    convex K is a Lipschitz neighbourhood retract of R^n in the sense of
    4.1.29, p. 386, retracted by its nearest point map (4.1.16,
    p. 373). *)
Lemma indecomposable_convex_retract : Retract K.
Proof.
exists (setT : set XT), (P : XT -> XT); split.
  split.
  - exists setT; split; first exact: openT.
    by rewrite setIT.
  - by [].
  - move=> x _; exact: (@euclidean_convex_nearest_map_range R n A P hP x).
  - move=> x hx; exact: (@euclidean_convex_nearest_map_fixed R n A P hP x hx).
exact: metric_lipschitz_of_bound indecomposable_convex_map_bound.
Qed.

(** Source for [indecomposable_convex_push]: the image P_# T of a flat
    current T, Federer 4.1.14, p. 371; 0 for currents that are not
    flat.  Definition. *)
Definition indecomposable_convex_push p (T : C p) : C p :=
  @flat_compactness_push R h2 n P indecomposable_convex_map_local p T.

Local Notation push p T := (@indecomposable_convex_push p T).

(** Source for [indecomposable_integral_flat]: I_m(R^n) is contained
    in F_m(R^n), 4.1.24, p. 381. *)
Lemma indecomposable_integral_flat p (T : C p) : integral p T -> Flat p T.
Proof.
move=> hT.
exact: (rectifiable_current_is_flat_finite_mass
  (integral_current_is_rectifiable hT)).1.
Qed.

(** Source for [indecomposable_convex_push_rect]: P_# maps R_m(R^n)
    into R_(m,K)(R^n), since spt P_# T c P(spt T) c K (4.1.14,
    p. 371, 4.1.24, p. 380, and 4.1.29, p. 386). *)
Lemma indecomposable_convex_push_rect p (T : C p) :
  Rectifiable p T -> Rect p K (push p T).
Proof.
move=> hT.
apply: (proj2 (@rectifiable_neighbourhood_retract_index R h2 n Full hFull K
  indecomposable_convex_retract p (push p T))).
split.
  exact: (@flat_compactness_push_rectifiable R h2 n P
    indecomposable_convex_map_local p T hT).
move=> x hx.
have hF : Flat p T := (rectifiable_current_is_flat_finite_mass hT).1.
have [y _ <-] := @flat_compactness_push_support R h2 n P
  indecomposable_convex_map_local p T hF x hx.
exact: (@euclidean_convex_nearest_map_range R n A P hP y).
Qed.

(** Source for [indecomposable_convex_push_boundary]: boundary P_# T =
    P_# boundary T, Federer 4.1.14, p. 371. *)
Lemma indecomposable_convex_push_boundary p (T : C p.+1) :
  Flat p.+1 T -> bd p (push p.+1 T) = push p (bd p T).
Proof.
move=> hT; exact: esym (@flat_compactness_push_boundary R h2 n P
  indecomposable_convex_map_local p T hT).
Qed.

(** Source for [indecomposable_convex_push_integral]: P_# maps
    I_m(R^n) into I_(m,K)(R^n), Federer 4.1.14, p. 371, 4.1.24,
    p. 381; used for the fillings X and Y of 4.2.25, p. 420. *)
Lemma indecomposable_convex_push_integral p (T : C p) :
  integral p T -> Integral p K (push p T).
Proof.
case: p T=> [|j] T hT.
  exact: indecomposable_convex_push_rect (integral_current_is_rectifiable hT).
split.
  exact: indecomposable_convex_push_rect (integral_current_is_rectifiable hT).
rewrite (indecomposable_convex_push_boundary (indecomposable_integral_flat hT)).
apply: indecomposable_convex_push_rect.
have [L hL] := hT.
by exists L; exact: hL.2.
Qed.

(** Source for [indecomposable_convex_push_fixed]: P_# T = T for T in
    I_(m,K)(R^n), since P is the identity on K (4.1.15, p. 372; the
    "T = f_# T" of 4.2.17, p. 415). *)
Lemma indecomposable_convex_push_fixed p (T : C p) :
  Integral p K T -> push p T = T.
Proof.
move=> hT.
have hR :=
  @integral_current_is_rectifiable_supported R h2 n Full hFull K p T hT.
apply: (@flat_compactness_push_fixed R h2 n P indecomposable_convex_map_local
  p T).
  exact: indecomposable_integral_flat (indecomposable_integral_supported hT).
move=> x hx.
apply: (@euclidean_convex_nearest_map_fixed R n A P hP x).
exact: (@rectifiable_current_support R h2 n p Full hFull K T hR x hx).
Qed.

(** Source for [indecomposable_convex_push_mass]: M(P_# T) <= Lip(P)^m
    M(T) <= M(T), Federer 4.1.14, p. 371, for T in R_m(R^n). *)
Lemma indecomposable_convex_push_mass p (T : C p) :
  Rectifiable p T -> (M p (push p T) <= M p T)%E.
Proof.
move=> hT.
have [hF hM] := rectifiable_current_is_flat_finite_mass hT.
have h := @flat_compactness_push_mass R h2 n P indecomposable_convex_map_local
  p T 1 hF hM indecomposable_convex_map_bound.
by rewrite expr1n mul1e in h.
Qed.

(** Source for [indecomposable_convex_push_normal_mass]: N(P_# T) <=
    N(T) for T in I_m(R^n), Federer 4.1.14, p. 371, and 4.1.7,
    p. 358. *)
Lemma indecomposable_convex_push_normal_mass p (T : C p) :
  integral p T -> (N p (push p T) <= N p T)%E.
Proof.
case: p T=> [|j] T hT.
  exact: indecomposable_convex_push_mass (integral_current_is_rectifiable hT).
change (M j.+1 (push j.+1 T) + M j (bd j (push j.+1 T)) <=
  M j.+1 T + M j (bd j T))%E.
rewrite (indecomposable_convex_push_boundary (indecomposable_integral_flat hT)).
apply: leeD.
  exact: indecomposable_convex_push_mass (integral_current_is_rectifiable hT).
apply: indecomposable_convex_push_mass.
have [L hL] := hT.
by exists L; exact: hL.2.
Qed.

(** Source for [indecomposable_convex_push_normal_mass_real]: N(P_# T)
    <= N(T) for T in I_m(R^n), in real numbers. *)
Lemma indecomposable_convex_push_normal_mass_real p (T : C p) :
  integral p T -> nm p (push p T) <= nm p T.
Proof.
move=> hT.
have hPT := indecomposable_integral_supported
  (indecomposable_convex_push_integral hT).
have h := indecomposable_convex_push_normal_mass hT.
rewrite (indecomposable_normal_mass_real hT)
  (indecomposable_normal_mass_real hPT) lee_fin in h.
exact: h.
Qed.

(** Source for [indecomposable_convex_push_sub]: P_# (T - S) = P_# T -
    P_# S for flat T, S, Federer 4.1.14, p. 371. *)
Lemma indecomposable_convex_push_sub p (T S : C p) :
  integral p T -> integral p S -> push p (T - S) = push p T - push p S.
Proof.
move=> hT hS.
exact: (@flat_compactness_push_sub R h2 n P indecomposable_convex_map_local
  p T S (indecomposable_integral_flat hT) (indecomposable_integral_flat hS)).
Qed.

(** Source for [indecomposable_convex_part]: Federer 4.2.25, p. 421,
    the decomposition procedure: if T in I_(m,K)(R^n) and
    N(T) = N(Q) + N(T - Q), then P_# Q lies in I_(m,K)(R^n),
    N(T) = N(P_# Q) + N(T - P_# Q), N(P_# Q) = N(Q) and
    N(T - P_# Q) = N(T - Q). *)
Lemma indecomposable_convex_part p (T Q : C p) :
  Integral p K T -> part T Q ->
  [/\ Integral p K (push p Q), part T (push p Q),
    nm p (push p Q) = nm p Q & nm p (T - push p Q) = nm p (T - Q)].
Proof.
move=> hTK hTQ.
have hT := indecomposable_integral_supported hTK.
have [hQ e] := (indecomposable_part_real Q hT).1 hTQ.
have hD := indecomposable_integral_sub hT hQ.
have hPQK := indecomposable_convex_push_integral hQ.
have hPQ := indecomposable_integral_supported hPQK.
have eD : T - push p Q = push p (T - Q).
  rewrite (indecomposable_convex_push_sub hT hQ).
  by rewrite (indecomposable_convex_push_fixed hTK).
have h1 := indecomposable_convex_push_normal_mass_real hQ.
have h2' := indecomposable_convex_push_normal_mass_real hD.
have h3 := indecomposable_normal_mass_add_real hPQ
  (indecomposable_integral_sub hT hPQ).
rewrite addrC subrK eD in h3.
have e1 : nm p (push p Q) = nm p Q by lra.
have e2 : nm p (T - push p Q) = nm p (T - Q) by rewrite eD; lra.
split=> //.
apply/(indecomposable_part_real (push p Q) hT); split=> //.
by rewrite e1 e2.
Qed.
End IndecomposableCurrentRetraction.
