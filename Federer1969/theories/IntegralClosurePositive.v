(** Federer (1969), 4.2.16, p. 414, proof of (1) for m > 0:

      "In case m > 0 we first observe that
         F_K(boundary T - boundary Q_i) -> 0 as i -> oo,
       inductively use (1) with m replaced by m - 1 to infer
       boundary T in I_(m-1,K)(R^n), and apply 4.2.10 to select
         R in I_m(R^n) with boundary R = boundary T, hence
         boundary (T - R) = 0.
       In view of 4.1.29 it will suffice to prove T - R in R_m(R^n).
       Replacing T, Q_i and K by T - R, Q_i - R and the convex hull of
       K u spt R, we assume from now on that boundary T = 0."

    Here m = k + 1.  For m >= 2 the current R comes from the statement of
    4.2.10, p. 408, in degree k.  For m = 1 the book applies 4.2.10 in
    degree 0, where the library statement of 4.2.10 is empty; the current
    R is the cone delta_0 join boundary T of 4.1.11, p. 365, over the
    integral polyhedral 0-chain boundary T (4.1.32, p. 392), and
    boundary R = boundary T because (boundary T)(1) = 0.  The convex hull
    of K u spt R is replaced by a closed ball containing K and spt R
    (IntegralClosureBall).  The cycle case is IntegralClosureCycle. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealMetricBackground RealNormUP
  NormMetric NormDifferentialUP InnerNorm InnerConvex HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  SmoothCompactSet CurrentDomain CurrentSpaces CurrentBoundary
  CurrentBoundarySquared CurrentIntegrationCriterion CurrentMassSealed
  CurrentMassBasic CompactRepresentedCurrentMass CurrentCompactBoundarySmooth
  CurrentCompactSmoothValue CurrentCompactBoundaryTotal CurrentDirac
  CurrentDiracSmooth CurrentCompactElementaryPushforwards CurrentJoinSealed
  CurrentJoinBoundaryDegree CurrentJoinBoundaryBothZero
  CurrentDegreeTransportIdentity CurrentFlatNorm CurrentFlatBoundary
  CurrentFlatCompactMonotone NormalCurrentsUP NormalCurrentLinear
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentMonotone
  IntegralCurrentAlgebra IntegralCurrentNegate
  RectifiableCurrentApproximationUP RectifiableCurrentAlgebra
  RectifiableNeighbourhoodRetract PolyhedralCurrentAlgebra
  PolyhedralPointJoins RectifiableZeroPolyhedral
  LipschitzNeighbourhoodRetractUP BoundaryRectifiabilityIsoperimetric
  BoundaryRectifiabilityLocalReplacement IntegralClosureStatements
  IntegralClosureBall IntegralClosureCycle.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IntegralClosurePositive.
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
Local Notation C k := (@current_space R h2 n Full hFull k).
Local Notation bd k := (@current_boundary R h2 n k Full hFull).
Local Notation spt k := (@current_support R h2 n Full hFull k).
Local Notation F k K := (@current_flat_norm R h2 n k Full hFull K).
Local Notation Normal k K :=
  (@normal_currents_supported_in R h2 n Full hFull k K).
Local Notation Integral k K :=
  (@is_integral_current_supported_in R h2 n Full hFull k K).
Local Notation Rect k K :=
  (@is_rectifiable_current_supported_in R h2 n k Full hFull K).
Local Notation Retract K :=
  (@is_metric_lipschitz_neighbourhood_retract R XT Full
    (smooth_compact_carrier K)).
Local Notation point := (@dirac_current R h2 n Full hFull).

(** Source for [integral_closure_boundary_integral]: Federer 4.2.16,
    p. 414, "In case m > 0 we first observe that F_K(boundary T -
    boundary Q_i) -> 0 as i -> oo, inductively use (1) with m replaced
    by m - 1 to infer boundary T in I_(m-1,K)(R^n)".  Direct
    formalisation for m = k + 1, with F_K(boundary X) <= F_K(X) (4.1.12,
    p. 367) and boundary T in N_(k,K)(R^n) (4.1.7, p. 358). *)
Lemma integral_closure_boundary_integral k (K : Index) (hK : Retract K)
    (T : C k.+1) :
  @integral_closure_flat_statement R h2 n k -> Normal k.+1 K T ->
  (forall epsilon : R, 0 < epsilon -> exists Q : C k.+1,
    Integral k.+1 K Q /\ (F k.+1 K (T - Q) < epsilon%:E)%E) ->
  Integral k K (bd k T).
Proof.
move=> hFlat hT hApprox.
apply: (hFlat K hK).
  apply: integral_closure_boundary_normal hT.2 _.
  exact: (compact_represented_current_finite_mass hT.1.1.2
    (current_compact_boundary_compact hT.1.2)).
move=> epsilon hEpsilon.
have [Q [hQ hTQ]] := hApprox epsilon hEpsilon.
exists (bd k Q); split; first exact: integral_current_boundary_supported hQ.
rewrite -(linB (hom_linear (@current_boundary R h2 n k Full hFull))).
exact: le_lt_trans (current_flat_boundary_bound K (T - Q)) hTQ.
Qed.

(** Source for [integral_closure_filling]: Federer 4.2.16, p. 414,
    "apply 4.2.10 to select R in I_m(R^n) with boundary R = boundary T".
    Direct formalisation for m = k + 1 >= 2, from the statement of
    4.2.10, p. 408, in degree k.  For m = 1 (k = 0) the statement of
    4.2.10 in degree 0 is empty; here R = delta_0 join boundary T
    (4.1.11, p. 365), which belongs to P_1(R^n) by 4.1.32, p. 392,
    because boundary T in I_(0,K)(R^n) = P_(0,K)(R^n) (4.1.24, p. 381),
    and boundary R = (delta_0)(1) boundary T - (boundary T)(1) delta_0 =
    boundary T, since (boundary T)(1) = T(d1) = 0 (correction recorded in
    the report). *)
Lemma integral_closure_filling k (K : Index) (T : C k.+1) :
  @isoperimetric_4_2_10_statement R h2 n k ->
  @is_normal_current R h2 n Full hFull k.+1 T ->
  Integral k K (bd k T) ->
  exists S : C k.+1, @is_integral_current R h2 n Full hFull k.+1 S /\
    bd k S = bd k T.
Proof.
case: k K T => [|j] K T hIso hT hB; last first.
  have hCycle : bd j (bd j.+1 T) = 0 by rewrite current_boundary_squared.
  have hInt : @is_integral_current R h2 n Full hFull j.+1 (bd j.+1 T).
    by exists K.
  have [S [hS [hSB _]]] := hIso hFull (bd j.+1 T) hInt hCycle.
  by exists S.
have [c [hc [hKc _]]] := integral_closure_common_ball K K.
pose L := closed_ball_index (0 : X) c.
have h0 : smooth_compact_carrier L 0.
  by change (NX (0 - 0) <= c); rewrite subr0 inner_norm0.
have hPoly := (@rectifiable_zero_polyhedral_iff R h2 n Full hFull K
  (bd 0%N T)).1 hB.
have [hBC hJoin] := integral_polyhedral_point_join_fixed h0 hKc
  (@integral_closure_ball_convex R n 0 c) hPoly.
pose hP := @current_compact_dirac_support R h2 n Full hFull (0 : X) Logic.I.
exists (@CurrentJoin.value R h2 n 0%N 0%N (point 0) (bd 0%N T) hP hBC).
split.
  exists L; exact: integral_polyhedral_current_integral_supported (hJoin hBC).
have hBoundary := @current_join_boundary_both_zero R h2 n (point 0)
  (bd 0%N T) hP hBC.
rewrite /current_join_boundary /current_join_successor
  current_degree_transport_identity in hBoundary.
have hTotal : @current_compact_total R h2 n Full hFull (bd 0%N T) hBC = 0.
  rewrite (Prop_irrelevance hBC (current_compact_boundary_compact hT.2)).
  exact: current_compact_boundary_total_zero.
rewrite hBoundary hTotal scale0r subr0.
by rewrite (@dirac_current_total R h2 n Full hFull 0 Logic.I hP) scale1r.
Qed.

(** Source for [integral_closure_flat_step]: Federer 4.2.16, p. 414,
    proof of (1) for m > 0, assuming (1) for m - 1: from "In case m > 0"
    to "Applying 4.2.15 we conclude T in I_m(R^n)".  Direct formalisation
    for m = k + 1 under the statement of 4.2.10, p. 408, in degree k in
    R^n and in R^(k+1).  The convex hull of K u spt R is replaced by a
    closed ball L containing K and spt R; T - R in R_m(R^n) by the cycle
    case, T = (T - R) + R in R_(m,K)(R^n) by 4.1.29, p. 386, and
    boundary T in R_(m-1,K)(R^n), so that T in I_(m,K)(R^n). *)
Theorem integral_closure_flat_step k :
  @integral_closure_flat_statement R h2 n k ->
  @isoperimetric_4_2_10_statement R h2 n k ->
  @isoperimetric_4_2_10_statement R h2 k.+1 k ->
  @integral_closure_flat_statement R h2 n k.+1.
Proof.
move=> hFlat hIsoN hIsoTop K hK T hT hApprox.
have hB := integral_closure_boundary_integral hK hFlat hT hApprox.
have [S [[KS hS] hSB]] := integral_closure_filling hIsoN hT.1 hB.
have [c [hc [hKc hSc]]] := integral_closure_common_ball K KS.
pose L := closed_ball_index (0 : X) c.
have hL : Retract L := integral_closure_ball_retract 0 hc.
have hSL : Integral k.+1 L S := integral_current_compact_monotone hSc hS.
have hSN : Normal k.+1 L S := integral_current_normal_supported hSL.
have hTL : spt k.+1 T `<=` smooth_compact_carrier L.
  by move=> x hx; apply: hKc; exact: hT.2 x hx.
have hDN : Normal k.+1 L (T - S).
  split; last exact: integral_closure_difference_support hTL hSN.2.
  have h := @normal_current_linear R h2 n Full hFull k.+1 (-1) S T
    hSN.1 hT.1.
  by rewrite scaleN1r addrC in h.
have hDCycle : bd k (T - S) = 0.
  rewrite (linB (hom_linear (@current_boundary R h2 n k Full hFull))).
  by rewrite hSB subrr.
have hDApprox (epsilon : R) : 0 < epsilon -> exists Q : C k.+1,
    Integral k.+1 L Q /\ (F k.+1 L (T - S - Q) < epsilon%:E)%E.
  move=> hEpsilon.
  have [Q [hQ hTQ]] := hApprox epsilon hEpsilon.
  have hQL : Integral k.+1 L Q := integral_current_compact_monotone hKc hQ.
  exists (Q - S); split.
    exact: integral_current_add_supported hQL
      (integral_current_negate_supported hSL).
  have -> : T - S - (Q - S) = T - Q by rewrite opprB addrA subrK.
  exact: le_lt_trans (current_flat_compact_monotone hKc (T - Q)) hTQ.
have hRectD := integral_closure_cycle_rectifiable hFlat hL hDN hDCycle
  hDApprox hIsoN hIsoTop.
have hDRectL : Rect k.+1 L (T - S) :=
  (rectifiable_neighbourhood_retract_index hL (T - S)).2 (conj hRectD hDN.2).
have hTRectL : Rect k.+1 L T.
  have -> : T = (T - S) + S by rewrite subrK.
  exact: rectifiable_current_add hDRectL
    (integral_current_is_rectifiable_supported hSL).
have hTRect : @is_rectifiable_current R h2 n Full hFull k.+1 T.
  by exists L.
split; first exact: (rectifiable_neighbourhood_retract_index hK T).2
  (conj hTRect hT.2).
exact: integral_current_is_rectifiable_supported hB.
Qed.
End IntegralClosurePositive.
