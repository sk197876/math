(** Federer (1969), 4.2.15, pp. 411-413, without additional hypotheses:
    the isoperimetric inequality 4.2.10, p. 408 ([federer_4_2_10]), in
    degree m - 1 in R^n and in R^m discharges the two premises of
    [federer_4_2_15_of_isoperimetric].  If T in N_m(R^n), m > 0,
    boundary T = 0 and, for every a in R^n,
    boundary [T restricted to B(a,r)] in R_(m-1)(R^n) for L^1 almost all
    r > 0, then T in R_m(R^n). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  NormOpenDomainLaws CurrentSpaces CurrentBoundary NormalCurrentsUP
  IntegralCurrentClassesUP BoundaryRectifiabilityIsoperimetric
  BoundaryRectifiabilityBallSlice BoundaryRectifiabilityTheorem
  IntegralIsoperimetricTheorem.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section BoundaryRectifiabilityUnconditional.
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

(** Source for [federer_4_2_15]: Federer 4.2.15, p. 411, direct
    formalisation of the statement, with the proof on pp. 411-413, for
    m = k + 1 > 0: "If T in N_m(R^n), m > 0, boundary T = 0, and if for
    each a in R^n, boundary [T restricted to B(a,r)] in R_(m-1)(R^n) for
    L^1 almost all r > 0, then T in R_m(R^n)"; the premises of
    [federer_4_2_15_of_isoperimetric] are discharged by 4.2.10, p. 408. *)
Theorem federer_4_2_15 k (T : C k.+1)
    (hNormal : @is_normal_current R h2 n Full hFull k.+1 T) :
  bd k T = 0 ->
  has_rectifiable_ball_boundaries hNormal.1.1 ->
  @is_rectifiable_current R h2 n Full hFull k.+1 T.
Proof.
move=> hCycle hRect.
exact: (federer_4_2_15_of_isoperimetric hCycle hRect
  (@federer_4_2_10 R h2 n k) (@federer_4_2_10 R h2 k.+1 k)).
Qed.

End BoundaryRectifiabilityUnconditional.
