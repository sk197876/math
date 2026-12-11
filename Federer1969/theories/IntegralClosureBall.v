(** Federer (1969), 4.2.16, p. 414, proof of (1) for m > 0: supporting
    facts on closed balls B(a,r) = {x : |x - a| <= r}.

    "Replacing T, Q_i and K by T - R, Q_i - R and the convex hull of
    K u spt R, we assume from now on that boundary T = 0."  The convex hull
    is replaced here by a closed ball containing K and spt R; a closed ball
    is convex and a compact Lipschitz neighbourhood retract (4.1.29,
    p. 386), by the radial retraction of 3.3.19, p. 303.

    "Whenever r satisfies these conditions we inductively use (2) and (1)
    with m replaced by m - 1 to infer boundary [Q_i restricted B(a,r)] in
    I_(m-1)(R^n)."  Assertion (2) needs Q_i restricted B(a,r) in
    R_(m,L)(R^n) and M(boundary [Q_i restricted B(a,r)]) < oo.  The first
    holds for every r: Q restricted B(a,r) = Q - Q restricted {x :
    |x - a| > r}, and the restriction of a rectifiable current to an open
    set is rectifiable (4.1.28, p. 385); the retract property of L gives
    the index L (4.1.29, p. 386).  The second holds for L^1 almost all r,
    by the slice formula of 4.2.1, p. 395. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology num_normedtype.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm InnerMetric InnerConvex InnerClosedBallConvex
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  NormOpenDomainLaws SmoothCompactSet CurrentDomain CurrentSpaces
  CurrentBoundary CurrentIntegrationCriterion CurrentMassSealed
  CurrentMassBasic CurrentFiniteMassTriangle CompactRepresentedCurrentMass
  CurrentCompactBoundarySmooth CurrentMeasurableRestriction CurrentSlicesUP
  CurrentSliceNormal CurrentSliceFlatLength NormalCurrentsUP
  IntegralCurrentClassesUP RectifiableCurrentApproximationUP
  RectifiableCurrentBasic RectifiableCurrentAlgebra RectifiableCurrentNegate
  RectifiableNeighbourhoodRetract AdmissibleDeformationRectifiableIndex
  LipschitzUP LipschitzBasic MetricLocalLipschitzContinuity
  LipschitzNeighbourhoodRetractUP EuclideanSubmanifoldUP
  MetricClosedBalls RadialBallRetractionUP EuclideanRadialBallRetraction
  LebesgueScalarMeasure MeasureUP MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationPushforward BoundaryRectifiabilityBallSlice
  BoundaryRectifiabilityLocalReplacement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IntegralClosureBall.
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
Local Notation UT := (current_domain R n Full).
Local Notation C k := (@current_space R h2 n Full hFull k).
Local Notation M k := (@CurrentMass.value R h2 n k Full hFull).
Local Notation bd k := (@current_boundary R h2 n k Full hFull).
Local Notation spt k := (@current_support R h2 n Full hFull k).
Local Notation Rect k K :=
  (@is_rectifiable_current_supported_in R h2 n k Full hFull K).
Local Notation Representable k :=
  (@is_integration_representable_current R h2 n k Full hFull).
Local Notation restrict k T hT A hA :=
  (@current_measurable_restriction R h2 n k Full hFull T hT A hA).
Local Notation Retract K :=
  (@is_metric_lipschitz_neighbourhood_retract R XT Full
    (smooth_compact_carrier K)).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation hL1 := (lebesgue_scalar_is_measure R).
Local Notation Ball a r :=
  (@current_slice_closed_sublevel R n Full (@ball_distance R n a) r).
Local Notation hBall k T hT a r :=
  (@current_slice_closed_sublevel_measurable R h2 n Full hFull
    (@ball_distance R n a) (@ball_distance_continuous R n a) k T hT r).
Local Notation huBall a :=
  (metric_local_lipschitz_continuous_whole
    (metric_lipschitz_is_local (@ball_distance_lipschitz R n a))).

(** Source for [integral_closure_ball_retract]: Federer 4.2.16, p. 414,
    "the convex hull of K u spt R", which must be a compact Lipschitz
    neighbourhood retract for the use of (1) and (2) with m replaced by
    m - 1; here a closed ball replaces the convex hull (correction of the
    construction, recorded in the report).  Supporting lemma: B(a,c) is a
    Lipschitz neighbourhood retract of R^n in the sense of 4.1.29, p. 386,
    by the radial retraction of 3.3.19, p. 303, with Lipschitz constant 1
    on the neighbourhood R^n. *)
Lemma integral_closure_ball_retract (a : X) (c : R) :
  0 <= c -> Retract (closed_ball_index a c).
Proof.
move=> hc.
have [P hP] := @euclidean_radial_ball_retraction_exists R n a c hc.
have hSym (x y : X) : NX (x - y) = NX (y - x).
  by rewrite -opprB inner_normN.
exists (setT : set XT), (P : XT -> XT); split.
  split.
  - exists setT; split; first exact: openT.
    by rewrite setIT.
  - by [].
  - move=> x _.
    have hx : NX (a - P x) <= c := radial_ball_retraction_range hP x.
    change (NX (P x - a) <= c); by rewrite hSym.
  - move=> x hx; apply: (radial_ball_retraction_fixed hP).
    have hx' : NX (x - a) <= c := hx.
    change (NX (a - x) <= c); by rewrite hSym.
exists 1; split; first exact: ltr01.
split; first exact: ler01.
move=> x y _ _.
exact: (radial_ball_retraction_nonexpanding hP).2 x y Logic.I Logic.I.
Qed.

(** Source for [integral_closure_ball_convex]: Federer 4.2.16, p. 414,
    "the convex hull of K u spt R"; the closed ball replacing it is
    convex, 1.7.13, p. 37.  Supporting lemma, used for the cone over a
    polyhedral 0-chain in 4.1.32, p. 392. *)
Lemma integral_closure_ball_convex (a : X) (c : R) :
  is_inner_convex (smooth_compact_carrier (closed_ball_index a c)).
Proof.
have hSym (x y : X) : NX (x - y) = NX (y - x).
  by rewrite -opprB inner_normN.
have hConvex := @inner_metric_closed_ball_convex R X
  (@euclidean_inner_product R n) (@euclidean_inner_productP R n) a c.
move=> x y hx hy t ht0 ht1.
have hx' : NX (a - x) <= c by rewrite hSym; exact: hx.
have hy' : NX (a - y) <= c by rewrite hSym; exact: hy.
have hz : NX (a - ((1 - t) *: x + t *: y)) <= c :=
  hConvex x y hx' hy' t ht0 ht1.
change (NX ((1 - t) *: x + t *: y - a) <= c); by rewrite hSym.
Qed.

(** Source for [integral_closure_common_ball]: Federer 4.2.16, p. 414,
    "the convex hull of K u spt R" is compact and contains K and spt R;
    here a closed ball B(0,c) contains two given compact sets.
    Supporting lemma (compact sets are bounded, 2.10.21 and 2.2.8). *)
Lemma integral_closure_common_ball (K1 K2 : Index) :
  exists c : R, 0 <= c /\
    smooth_compact_carrier K1 `<=`
      smooth_compact_carrier (closed_ball_index 0 c) /\
    smooth_compact_carrier K2 `<=`
      smooth_compact_carrier (closed_ball_index 0 c).
Proof.
have [c1 hc1] := admissible_compact_norm_bound (smooth_compact_is_compact K1).
have [c2 hc2] := admissible_compact_norm_bound (smooth_compact_is_compact K2).
have hc : 0 <= `|c1| + `|c2| by rewrite addr_ge0.
exists (`|c1| + `|c2|); split; first exact: hc.
split=> x hx; change (NX (x - 0) <= `|c1| + `|c2|); rewrite subr0.
- apply: le_trans (hc1 x hx) _; apply: le_trans (ler_norm c1) _.
  by rewrite lerDl.
- apply: le_trans (hc2 x hx) _; apply: le_trans (ler_norm c2) _.
  by rewrite lerDr.
Qed.

(** Source for [integral_closure_ball_restriction_rectifiable]: Federer
    4.2.16, p. 414, "we inductively use (2) ... to infer
    boundary [Q_i restricted B(a,r)] in I_(m-1)(R^n)", which needs
    Q_i restricted B(a,r) in R_m(R^n).  Supporting lemma: if L is a
    compact Lipschitz neighbourhood retract and Q in R_(m,L)(R^n), then
    Q restricted B(a,r) = Q - Q restricted {x : |x - a| > r} belongs to
    R_(m,L)(R^n) for every r (4.1.28, p. 385, for the restriction to an
    open set; 4.1.29, p. 386, for the index L; 4.1.24, p. 380, for the
    group property). *)
Lemma integral_closure_ball_restriction_rectifiable m (L : Index)
    (hL : Retract L) (Q : C m) (hQ : Representable m Q) (a : X) (r : R) :
  Rect m L Q -> Rect m L (restrict m Q hQ (Ball a r) (hBall m Q hQ a r)).
Proof.
move=> hRect.
have hOver := @current_slice_strict_superlevel_measurable R h2 n Full hFull
  (@ball_distance R n a) (@ball_distance_continuous R n a) m Q hQ r.
have hPartition (z : UT) : Ball a r z <->
    ~ @current_slice_strict_superlevel R n Full (@ball_distance R n a) r z.
  rewrite /current_slice_closed_sublevel /current_slice_strict_superlevel /=.
  split; first by move=> hz hlt; move: hz; rewrite leNgt hlt.
  by move=> hz; rewrite leNgt; apply/negP.
have hPair := @current_measurable_restriction_complement_pair R h2 n m Full
  hFull Q hQ _ _ (hBall m Q hQ a r) hOver hPartition.
have hO : @open XT [set x | r < @ball_distance R n a x].
  exact: ((@continuousP XT (real_line_metric R) _).1
    (@ball_distance_continuous R n a) _ (@open_gt R r)).
have hWhole : @is_rectifiable_current R h2 n Full hFull m Q by exists L.
have hOpen := @rectifiable_current_open_restriction R h2 n Full hFull m Q hQ
  [set x | r < @ball_distance R n a x] hO hOver hWhole.
have hSupport : spt m (restrict m Q hQ _ hOver) `<=`
    smooth_compact_carrier L.
  move=> x hx; apply: (rectifiable_current_support hRect).
  exact: current_measurable_restriction_support_subset hx.
have hOL := (@rectifiable_neighbourhood_retract_index R h2 n Full hFull L hL
  m (restrict m Q hQ _ hOver)).2 (conj hOpen hSupport).
have hDifference : Q - restrict m Q hQ _ hOver =
    restrict m Q hQ (Ball a r) (hBall m Q hQ a r).
  by apply/eqP; rewrite subr_eq; apply/eqP.
rewrite -hDifference.
exact: rectifiable_current_add hRect (rectifiable_current_negate hOL).
Qed.

(** Source for [integral_closure_ball_boundary_mass]: Federer 4.2.16,
    p. 414, "Moreover 4.2.1 implies T restricted B(a,r) and
    Q_i restricted B(a,r) are normal currents for L^1 almost all r";
    here the finiteness of M(boundary [Q restricted B(a,r)]) needed for
    (2).  Supporting lemma: for a normal Q, boundary [Q restricted
    B(a,r)] = <Q,u,r+> + (boundary Q) restricted B(a,r) with
    u(x) = |x - a| (4.2.1, p. 395), and M <Q,u,r+> < oo for L^1 almost
    all r (4.2.1, p. 396). *)
Lemma integral_closure_ball_boundary_mass k (Q : C k.+1)
    (hQ : @is_normal_current R h2 n Full hFull k.+1 Q) (a : X) :
  measure_almost_everywhere L1 [set r |
    (M k (bd k (restrict k.+1 Q hQ.1.1 (Ball a r)
      (hBall k.+1 Q hQ.1.1 a r))) < +oo)%E].
Proof.
have hAe := @current_slice_plus_mass_finite_ae R h2 n k Full hFull
  (@ball_distance R n a) (@ball_distance_lipschitz R n a) Q hQ.
apply: (measure_almost_everywhere_mono hL1 _ hAe) => r /= hr.
have hForm := @current_slice_plus_closed_sublevel_form R h2 n k Full hFull
  (@ball_distance R n a) (huBall a) Q hQ.1.1 hQ.1.2 r.
have hW : hBall k.+1 Q hQ.1.1 a r =
    @current_slice_closed_sublevel_measurable R h2 n Full hFull
      (@ball_distance R n a) (huBall a) k.+1 Q hQ.1.1 r :=
  Prop_irrelevance _ _.
rewrite hW.
have hBoundaryMass : (M k (bd k Q) < +oo)%E.
  exact: (@compact_represented_current_finite_mass R h2 n k Full hFull
    (bd k Q) hQ.1.2 (current_compact_boundary_compact hQ.2)).
have hRestricted := @current_sublevel_restriction_mass_le R h2 n k Full hFull
  (@ball_distance R n a) (huBall a) (bd k Q) hQ.1.2 r.
have hD := le_lt_trans hRestricted hBoundaryMass.
set S := @current_slice_plus _ _ _ _ _ _ _ _ _ _ _ _ in hr hForm.
set B := bd k (restrict k.+1 Q hQ.1.1 _ _) in hForm *.
set D := restrict k (bd k Q) hQ.1.2 _ _ in hForm hD.
have hEq : B = S + D by rewrite hForm subrK.
rewrite hEq.
apply: (le_lt_trans (current_finite_mass_triangle hr hD)).
exact: lte_add_pinfty hr hD.
Qed.
End IntegralClosureBall.
