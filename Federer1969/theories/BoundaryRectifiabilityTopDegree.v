(** Federer (1969), 4.2.15, p. 413, lines 7–9: a normal current V of
    top degree m in R^m whose boundary is rectifiable is rectifiable.
    Federer applies this to g_# T_i: "Since boundary (g_# T_i) is in
    R_(m-1)(R^m) we see from 4.2.10 and 4.1.10 that g_# T_i is in
    I_m(R^m)".  For m > 1 the statement of 4.2.10 in degree m - 1
    gives S in I_m(R^m) with boundary S = boundary V; the compactly
    supported top-degree cycle V - S is the cone 0 join boundary
    (V - S) = 0 of 4.1.10 and 4.1.11, p. 364–365.  For m = 1 the
    statement of 4.2.10 in degree 0 has no content (4.1.7, p. 356,
    defines the boundary only in positive degree); there the
    boundary of V is an integral polyhedral 0-chain by
    R_0 = P_0 (4.1.24, p. 381), and the top-degree case of 4.1.32,
    p. 392, makes V integral polyhedral. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet CurrentSpaces CurrentSupportGeometry
  CurrentBoundary CurrentBoundarySquared CurrentCompactBoundarySmooth
  CurrentCompactSmoothAlgebra CurrentDirac CurrentCompactElementaryPushforwards
  CurrentJoinSealed
  CurrentJoinFiniteLinearity CurrentCompactTopPointJoin
  NormalCurrentsUP IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  RectifiableCurrentWitnesses RectifiableCurrentBasic RectifiableZeroPolyhedral
  PolyhedralCurrentUnion PolyhedralTopBoundary
  BoundaryRectifiabilityIsoperimetric.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section TopDegree.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variable j : nat.
Local Notation d := j.+1.
Local Notation X := (R_n R d).
Local Notation NX := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation C k := (@current_space R h2 d Full hFull k).
Local Notation bd k := (@current_boundary R h2 d k Full hFull).
Local Notation spt k := (@current_support R h2 d Full hFull k).
Local Notation Compact k T := (@compact (real_norm_metric_space hNX)
  (@current_support R h2 d Full hFull k T)).
Local Notation P := (@dirac_current R h2 d Full hFull (0 : X)).
Local Notation hP := (@current_compact_dirac_support R h2 d Full hFull
  (0 : X) Logic.I).

(** Source for [top_join_zero_current]: the cone 0 join Y over the
    zero current Y vanishes, Federer 4.1.11, p. 365. *)
Lemma top_join_zero_current (Y : C j) (hY : Compact j Y) :
  Y = 0 -> @CurrentJoin.value R h2 d 0%N j P Y hP hY = 0.
Proof. by move=> hY0; subst Y; exact: current_join_second_zero. Qed.

(** Source for [top_degree_cycle_zero]: a compactly supported
    current Z of degree m in R^m with boundary Z = 0 vanishes,
    because Z = 0 join boundary Z, Federer 4.1.10, p. 364, and
    4.1.11, p. 365, as used in 4.2.15, p. 413, line 8. *)
Lemma top_degree_cycle_zero (Z : C d) (hZ : Compact d Z) :
  bd j Z = 0 -> Z = 0.
Proof.
move=> hCycle.
rewrite (@current_compact_top_point_join_boundary R h2 d j Z hZ (0 : X)
  (erefl d)).
exact: top_join_zero_current.
Qed.

End TopDegree.

Section TopDegreeRectifiable.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Local Notation Full d := (fun _ : R_n R d => True).
Local Notation hFull d := (fun (x : R_n R d) (_ : True) =>
  @norm_full_domain_interior R (R_n R d)
    (inner_norm (@euclidean_inner_productP R d)) x).
Local Notation C d k := (@current_space R h2 d (Full d) (hFull d) k).
Local Notation bd d k := (@current_boundary R h2 d k (Full d) (hFull d)).
Local Notation Compact d k T := (@compact
  (real_norm_metric_space (inner_norm_real_norm
    (@euclidean_inner_productP R d)))
  (@current_support R h2 d (Full d) (hFull d) k T)).

(** Source for [top_degree_rectifiable_one]: the case m = 1 of
    [top_degree_rectifiable]: boundary V is in R_0 = P_0, Federer
    4.1.24, p. 381, and V is integral polyhedral by 4.1.32,
    p. 392. *)
Lemma top_degree_rectifiable_one (V : C 1%N 1%N) :
  @is_normal_current R h2 1%N (Full 1%N) (hFull 1%N) 1%N V ->
  @is_rectifiable_current R h2 1%N (Full 1%N) (hFull 1%N) 0%N
    (bd 1%N 0%N V) ->
  @is_rectifiable_current R h2 1%N (Full 1%N) (hFull 1%N) 1%N V.
Proof.
move=> hNormal hRect.
have hPoly := (rectifiable_zero_polyhedral_union_iff (bd 1%N 0%N V)).1 hRect.
have hVPoly := @integral_polyhedral_top_boundary R h2 1%N 0%N V hNormal.2
  (erefl 1%N) hPoly.
apply: integral_current_is_rectifiable.
exact: integral_polyhedral_current_is_integral.
Qed.

(** Source for [top_degree_rectifiable_succ]: the case m = i + 2 of
    [top_degree_rectifiable], from the statement of 4.2.10 in degree
    i + 1, Federer 4.2.15, p. 413, lines 7–9. *)
Lemma top_degree_rectifiable_succ i (V : C i.+2 i.+2) :
  @is_normal_current R h2 i.+2 (Full i.+2) (hFull i.+2) i.+2 V ->
  @is_rectifiable_current R h2 i.+2 (Full i.+2) (hFull i.+2) i.+1
    (bd i.+2 i.+1 V) ->
  @isoperimetric_inequality_with_constant R h2 i.+2
    (isoperimetric_4_2_10_constant R i.+2 i.+1) i ->
  @is_rectifiable_current R h2 i.+2 (Full i.+2) (hFull i.+2) i.+2 V.
Proof.
move=> hNormal [K hK] hIso.
have hCompact : Compact i.+2 i.+2 V := hNormal.2.
have hInt : @is_integral_current R h2 i.+2 (Full i.+2) (hFull i.+2) i.+1
    (bd i.+2 i.+1 V).
  exists K; split; first exact: hK.
  rewrite current_boundary_squared.
  exact: rectifiable_current_zero.
have [S [hS [hSB _]]] := hIso (hFull i.+2) (bd i.+2 i.+1 V) hInt
  (current_boundary_squared V).
have hSRect := integral_current_is_rectifiable hS.
have [L hL] := hSRect.
have hSCompact : Compact i.+2 i.+2 S.
  apply: (@current_support_compact_bound R h2 i.+2 i.+2 (Full i.+2)
    (hFull i.+2) L S).
  exact: rectifiable_current_support hL.
have hZ : Compact i.+2 i.+2 (V - S).
  have h := @current_compact_linear_support R h2 i.+2 i.+2 (Full i.+2)
    (hFull i.+2) (-1) S V hSCompact hCompact.
  by rewrite scaleN1r addrC in h.
have hZero : V - S = 0.
  apply: (@top_degree_cycle_zero R h2 i.+1 _ hZ).
  by rewrite linearB /= hSB subrr.
have -> : V = S by apply/eqP; rewrite -subr_eq0 hZero.
exact: hSRect.
Qed.

(** Source for [top_degree_rectifiable]: if V is normal of degree m
    in R^m, boundary V is rectifiable and the statement of 4.2.10
    holds in degree m - 1 in R^m, then V is rectifiable, Federer
    4.2.15, p. 413, lines 7–9 (for m = 1 by 4.1.24, p. 381, and
    4.1.32, p. 392). *)
Theorem top_degree_rectifiable j (V : C j.+1 j.+1) :
  @is_normal_current R h2 j.+1 (Full j.+1) (hFull j.+1) j.+1 V ->
  @is_rectifiable_current R h2 j.+1 (Full j.+1) (hFull j.+1) j
    (bd j.+1 j V) ->
  @isoperimetric_4_2_10_statement R h2 j.+1 j ->
  @is_rectifiable_current R h2 j.+1 (Full j.+1) (hFull j.+1) j.+1 V.
Proof.
case: j V => [|i] V hNormal hRect hIso.
  exact: top_degree_rectifiable_one.
exact: top_degree_rectifiable_succ.
Qed.
End TopDegreeRectifiable.
