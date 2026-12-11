(** Federer (1969), 4.2.15, pp. 411–413: the boundary
    rectifiability theorem, conditional on the statement of 4.2.10.
    If T in N_m(R^n), m > 0, boundary T = 0 and, for every a in R^n,
    boundary [T restricted to B(a,r)] in R_(m-1)(R^n) for L^1 almost
    all r > 0, then T in R_m(R^n).  The isoperimetric inequality
    4.2.10, p. 408, is assumed in degree m - 1 in R^n (for the local
    replacement on pp. 411–412) and in degree m - 1 in R^m (for the
    images g_# T_i on p. 413); for m = 1 neither assumption has
    content (BoundaryRectifiabilityIsoperimetric). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP RealMetricBackground NormMetric
  NormDifferentialUP InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  SmoothCompactSet CurrentDomain CurrentSpaces CurrentBoundary
  CurrentIntegrationCriterion NormalCurrentsUP IntegralCurrentClassesUP
  CurrentAboveDimension RectifiableCurrentWitnesses
  ProjectedThickeningBounds
  BoundaryRectifiabilityIsoperimetric BoundaryRectifiabilityBallSlice
  BoundaryRectifiabilityLocalReplacement BoundaryRectifiabilityApproximation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section BoundaryRectifiabilityTheorem.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation C k := (@current_space R h2 n Full hFull k).
Local Notation bd k := (@current_boundary R h2 n k Full hFull).

(** Source for [federer_4_2_15_of_isoperimetric]: Federer 4.2.15,
    p. 411, statement, with the proof on pp. 411–413, for
    m = k + 1 > 0, under the statement of 4.2.10, p. 408, in
    degree m - 1 in R^n and in R^m. *)
Theorem federer_4_2_15_of_isoperimetric k (T : C k.+1)
    (hNormal : @is_normal_current R h2 n Full hFull k.+1 T) :
  bd k T = 0 ->
  has_rectifiable_ball_boundaries hNormal.1.1 ->
  @isoperimetric_4_2_10_statement R h2 n k ->
  @isoperimetric_4_2_10_statement R h2 k.+1 k ->
  @is_rectifiable_current R h2 n Full hFull k.+1 T.
Proof.
move=> hCycle hRect hIsoN hIsoTop.
case: (leqP k.+1 n) => hkn; last first.
  rewrite (current_above_dimension hkn T).
  exists (closed_ball_index 0 1).
  exact: (@rectifiable_current_zero R h2 n k.+1 Full hFull).
have [c0 [_ hc0]] := euclidean_compact_inner_norm_bound
  (compact_real_inner hNormal.2).
pose gamma := @isoperimetric_4_2_10_constant R n k.
have hgamma : 0 <= gamma.
  by rewrite /gamma /isoperimetric_4_2_10_constant mulr_ge0 ?exprn_ge0.
have hIso j : k = j.+1 ->
    @isoperimetric_inequality_with_constant R h2 n gamma j.
  by move=> hk; move: hIsoN; rewrite /gamma hk.
exists (closed_ball_index 0 (c0 + 5)).
exact: (approximation_supported hkn hCycle hgamma hIso hRect hIsoTop hc0).
Qed.

End BoundaryRectifiabilityTheorem.
