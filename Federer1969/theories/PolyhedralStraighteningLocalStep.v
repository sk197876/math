(** Federer (1969), 4.2.19, p. 416, lines 4-23: the local step of the
    proof.  For R in I_m(R^n), m = j + 1, with dR in P_(m-1)(R^n), and
    0 < t < 1, ||R|| almost all points b (the points of
    [straightening_good_point]) have arbitrarily small radii r > 0 with
    B(b, r) c R^n ~ spt dR, a diffeomorphism f of 3.1.23 and Psi in
    P_m(R^n) with spt Psi c B(b, 2 r) and
      M(Psi - f#[R restr B(b, r)]) < 2 (t^-m - 1) ||R|| B(b, r).
    The radius r is chosen below the bound of
    [straightening_density_radius], below the radius of 3.1.23 for the
    parameter (1 + t)/2, whose plane B(b, (1 + t) r / 2) contains
    B(b, t r), and below the distance from b to spt dR. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormDiffeomorphismUP NormOpenDomainLaws InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  MetricClosedBalls MetricOpenShrinking CurrentDomain CurrentSpaces
  CurrentBoundary CurrentMassSealed NormalCurrentsUP IntegralCurrentClassesUP
  IntegralCurrentInclusions IntegralCurrentUnionInclusions
  PolyhedralCurrentUnion CurrentWholeSupportClosed CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentOpenAmbientVariationSealed
  MeasureRestriction MetricDensities PartialFunctionUP EuclideanSubmanifoldUP
  SupportedStraighteningUP SubmanifoldSupportedStraightening
  SubmanifoldTangentPlane AffineSubspaceSpace BoundaryRectifiabilityBallSlice
  BoundaryRectifiabilityBallMass BoundaryRectifiabilityDensityNull
  PolyhedralStraighteningLocalStatement PolyhedralStraighteningGoodPoints
  PolyhedralStraighteningDensity PolyhedralStraighteningLocalBall.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralStraighteningLocalStep.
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
Local Notation bd k := (@current_boundary R h2 n k Full hFull).
Local Notation spt k := (@current_support R h2 n Full hFull k).

(** Source for [straightening_local_step]: Federer 4.2.19, p. 416,
    lines 4-23: the local step [straightening_local_step_statement] holds
    in every degree m = j + 1, by 4.1.28 (p. 385), 3.2.29 (p. 267),
    2.10.19(4) (p. 181), 3.1.23 (p. 236) and 4.2.10 (p. 408). *)
Theorem straightening_local_step (j : nat) :
  @straightening_local_step_statement R h2 n j.
Proof.
move=> T hT t hI hP ht.
have -> : hT = (integral_current_is_normal hI).1.1 := Prop_irrelevance _ _.
exists [set b | @straightening_good_point R h2 n j T hI b]; split.
  exact: (@straightening_good_points_full R h2 n j T hI hP).
move=> b [hbT hbd [q [hq hdq]] [B [hB hBb hdB]]].
split=> // rho hrho.
have /andP [ht0 ht1] := ht.
have hNX0 (x : X) : 0 <= NX x := real_seminorm_nonnegative hNX.1 x.
have hSym (x y : X) : NX (x - y) = NX (y - x).
  by rewrite -opprB inner_normN.
pose u := (1 + t) / 2.
have hu0 : 0 < u by rewrite /u; lra.
have hu1 : u < 1 by rewrite /u; lra.
have htu : t < u by rewrite /u; lra.
have hu : 0 < u < 1 by rewrite hu0 hu1.
have hq' : 0 < q%:R :> R by rewrite ltr0n.
have [d1 [hd1 hD1]] := @straightening_density_radius R h2 n j T
  (integral_current_is_normal hI) b B q%:R t hq' ht hdq hdB.
have [d2 [hd2 hS]] := federer_3_1_23 (leqnn 1) hB hBb hu.
have hOpen : @open XT (~` spt j (bd j T)).
  exact: closed_openC (@current_whole_support_closed R h2 n j hFull (bd j T)).
have [d3 [hd3 hBd]] := metric_open_contains_closed_ball hOpen hbd.
pose r := Num.min (rho / 2) (Num.min (d1 / 2) (Num.min (d2 / 2) d3)).
have hr0 : 0 < r by rewrite !lt_min !divr_gt0.
have hr1 : r <= rho / 2 by rewrite ge_min lexx.
have hr2 : r <= d1 / 2 by rewrite !ge_min lexx !orbT.
have hr3 : r <= d2 / 2 by rewrite !ge_min lexx !orbT.
have hr4 : r <= d3 by rewrite !ge_min lexx !orbT.
have hrd1 : 0 < r < d1 by rewrite hr0 /=; lra.
have hrd2 : r < d2 by lra.
exists r; split; first by rewrite hr0 /=; lra.
split.
  move=> x hx; apply: (hBd x).
  by change (NX (b - x) <= d3); rewrite hSym; exact: le_trans hx hr4.
have [F [G hFG]] := hS r hr0 hrd2.
have [W hW] := submanifold_tangent_plane (leqnn 1) hB hBb.
have [c [hc hineq]] := hD1 r hrd1.
case: hFG=> hD hLF hLG hFix hPlane.
have hui : u^-1 <= t^-1.
  by rewrite lef_pV2 ?posrE //; exact: ltW htu.
apply: (@straightening_local_ball R h2 n j T hI b B (affine_coset b W) t r c
  F G ht hr0 _ (affine_coset_base b W) hD _ _ hFix _ hc hineq).
- by exists b, W.
- move=> x y; apply: le_trans (hLF x y) _.
  by apply: ler_wpM2r; [exact: hNX0 | exact: hui].
- move=> x y; apply: le_trans (hLG x y) _.
  by apply: ler_wpM2r; [exact: hNX0 | exact: hui].
- move=> x hx.
  have hxu : NX (x - b) < u * r.
    by apply: le_lt_trans hx _; rewrite ltr_pM2r.
  have := hPlane x hxu.
  by rewrite hW.
Qed.
End PolyhedralStraighteningLocalStep.
