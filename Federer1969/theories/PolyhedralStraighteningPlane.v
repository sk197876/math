(** Federer (1969), 4.2.19, p. 416: "Since f(C_r) is contained in an m
    dimensional affine subspace of R^n, we see from 4.2.10 that the
    rectifiable current f#(R restr C_r) can be M approximated by an m
    dimensional integral polyhedral chain Psi so that ... and
    spt Psi c B(b, r)."  The second corollary of 4.2.10 (p. 408,
    [federer_4_2_10_affine_plane_closure]) gives no control of spt Psi.
    This file proves the version with supports: if spt T lies in the
    affine subspace A and in B(b, s), with b in A, then the approximating
    chains may be chosen with support in B(b, s + eta), for every
    eta > 0.  The proof is that of the registered corollary, with the
    index of g# T chosen as a closed ball of R^m about g(b). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity InnerNorm HilbertFormCompactness
  InnerMetric GrassmannAbbreviations EuclideanInnerProduct AffineMaps
  LipschitzUP SmoothCompactSet CurrentDomain CurrentSpaces CurrentBoundary
  CurrentMassSealed CurrentMassBasic CurrentMassFiniteAlgebra
  CurrentFiniteMassTriangle FlatCurrentsUP NormalCurrentsUP
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  PolyhedralCurrentUnion RectifiableCurrentApproximationUP
  RectifiableCurrentBasic RectifiableImageIntegral
  RectifiableCurrentPushforward AdmissibleDeformationRectifiableIndex
  VectorSetSum VectorSetSumLaws EuclideanClosedSupportTube
  BoundaryRectifiabilityLocalReplacement
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzComposition CurrentFlatIdentityPushforward
  CurrentFlatLipschitzSupportAgreement CurrentFlatSmoothPushforward
  CurrentNormalLipschitzMassBound CurrentCompactPushforwardAlgebra
  CurrentCompactMapProper CurrentLipschitzCompactImage FlatCurrentUnion
  EuclideanAffineSmooth PolyhedralAffineImages AffineSubspaceSpace
  AffinePlaneNonexpandingSection FlatBoxRigidityBox
  IntegralIsoperimetricClosure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralStraighteningBall.
Variable R : realType.
Variable p : nat.
Local Notation Y := (R_n R p).
Local Notation NY := (inner_norm (@euclidean_inner_productP R p)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R p)).
Local Notation tube := (@euclidean_closed_support_tube R p).

(** Source for [straightening_closed_ball_interior]: supporting lemma;
    a point z with |z - a| < s is interior to B(a, s), the compact index
    [closed_ball_index] of 4.1.1, p. 343; used for the supports in
    Federer 4.2.19, p. 416. *)
Lemma straightening_closed_ball_interior (a z : Y) (s : R) :
  NY (z - a) < s ->
  norm_domain_interior NY (smooth_compact_carrier (closed_ball_index a s)) z.
Proof.
move=> hz; exists (s - NY (z - a)); split; first by rewrite subr_gt0.
move=> h hh; change (NY (z + h - a) <= s).
have -> : z + h - a = (z - a) + h by rewrite addrAC.
apply: le_trans (real_seminorm_triangle hNY.1 _ _) _.
by lra.
Qed.

(** Source for [straightening_tube_ball_bound]: supporting lemma; if
    |y - a| <= c for y in A, then |x - a| <= c + r on the closed tube of
    radius r about A; used for the supports in Federer 4.2.19, p. 416. *)
Lemma straightening_tube_ball_bound (A : set Y) (a : Y) (c r : R) :
  (forall y, A y -> NY (y - a) <= c) ->
  forall x, tube A r x -> NY (x - a) <= c + r.
Proof.
move=> hA x; rewrite /euclidean_closed_support_tube.
move=> /vector_set_sum_membership [y [v [hy [hv ->]]]].
have -> : y + v - a = (y - a) + v by rewrite addrAC.
apply: le_trans (real_seminorm_triangle hNY.1 _ _) _.
exact: lerD (hA y hy) hv.
Qed.
End PolyhedralStraighteningBall.

Section PolyhedralStraighteningPlane.
Variable R : realType.
Hypothesis h2 : (1+1:R) != 0.
Variables m n : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation FullX := (fun _ : X => True).
Local Notation hFullX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullY := (fun (y : Y) (_ : True) =>
  @norm_full_domain_interior R Y NY y).
Local Notation CX := (@current_space R h2 n FullX hFullX m).
Local Notation CY := (@current_space R h2 m FullY hFullY m).
Local Notation sptX := (@current_support R h2 n FullX hFullX m).
Local Notation sptY := (@current_support R h2 m FullY hFullY m).
Local Notation MX := (@CurrentMass.value R h2 n m FullX hFullX).
Local Notation MY := (@CurrentMass.value R h2 m m FullY hFullY).
Local Notation FlatX := (@is_flat_current R h2 n m FullX hFullX).
Local Notation FlatY := (@is_flat_current R h2 m m FullY hFullY).
Local Notation hImX := (fun (x : X) (_ : True) => Logic.I).
Local Notation hImY := (fun (y : Y) (_ : True) => Logic.I).
Local Notation PushXY g hg T hT :=
  (@CurrentFlatLipschitzPushforward.value R h2 n m m FullX FullY hFullX
    hFullY g hImX hg T hT).
Local Notation PushYX f hf T hT :=
  (@CurrentFlatLipschitzPushforward.value R h2 m n m FullY FullX hFullY
    hFullX f hImY hf T hT).

(** Source for [straightening_affine_plane_ball_approximation]: Federer
    4.2.10, p. 408, second corollary ("every m dimensional rectifiable
    current in R^n, whose support is contained in some m dimensional
    affine subspace of R^n, belongs to the M closure of P_m(R^n)"), with
    the control of supports used in 4.2.19, p. 416 ("spt Psi c
    B(b, r)"): if moreover spt T c B(b, s) with b in the subspace, the
    approximating chains P may be chosen with spt P c B(b, s + eta). *)
Theorem straightening_affine_plane_ball_approximation (A : set X) (T : CX)
    (b : X) (s eta delta : R) :
  @is_affine_subspace_dim R X m A -> A b ->
  @is_rectifiable_current R h2 n FullX hFullX m T -> sptX T `<=` A ->
  (forall x, sptX T x -> NX (x - b) <= s) -> 0 < eta -> 0 < delta ->
  exists P : CX, [/\ is_integral_polyhedral_current P,
    (MX (T - P) < delta%:E)%E &
    forall x, sptX P x -> NX (x - b) <= s + eta].
Proof.
move=> hA hAb [K hK] hTA hTb heta hdelta.
have [f [g [hf [hg [hgf [hfA [hfiso hgL1]]]]]]] :=
  @affine_plane_nonexpanding_section_exists R n m A hA.
have hfL := @flat_box_affine_local R m n f hf.
have hgL := @flat_box_affine_local R n m g hg.
have hT : FlatX T by exists K; exact: rectifiable_current_flat_supported.
pose gT := PushXY g hgL T hT.
pose hgTF := proj1 (@CurrentFlatLipschitzPushforward.laws R h2 n m m FullX
  FullY hFullX hFullY g hImX hgL T hT).
have hgTR : @is_rectifiable_current R h2 m FullY hFullY m gT.
  exists (@current_lipschitz_compact_image R n m FullX FullY hFullX g hImX
    hgL K).
  exact: (@rectifiable_current_lipschitz_pushforward R h2 n m m FullX FullY
    hFullX hFullY g hImX hgL K T hT hK).
have he2 : 0 < eta / 2 by rewrite divr_gt0.
pose K' := closed_ball_index (g b) (s + eta / 2).
have hgTK : @is_rectifiable_current_supported_in R h2 m m FullY hFullY K'
    gT.
  apply: rectifiable_current_interior_index=> // y hy.
  apply: straightening_closed_ball_interior.
  have [x hx <-] := current_flat_lipschitz_pushforward_support hy.
  apply: le_lt_trans (hgL1 x b) _.
  by have := hTb x hx; lra.
have [P' [hP'I hP'S hgP]] :=
  isoperimetric_rectifiable_polyhedral_density hgTK hdelta he2.
have hP'N := integral_current_is_normal
  (integral_polyhedral_current_is_integral hP'I).
have [hP'F _] := normal_current_is_flat_finite_mass hP'N.
pose hSmooth := @euclidean_affine_map_smooth R m n FullY hFullY f hf.
pose hProper := @current_compact_map_proper R h2 m n m FullY FullX hFullY P'
  f hImY (norm_class_continuous (hSmooth 0%N)) hP'N.2.
exists (PushYX f hfL P' hP'F); split.
- rewrite (@current_flat_lipschitz_pushforward_smooth R h2 m n m FullY FullX
    hFullY hFullX f hImY hfL P' hP'F hSmooth hProper).
  exact: (@integral_polyhedral_affine_union R h2 m n m f hf P' hP'N.2 hP'I).
- have hDF : FlatY (gT - P').
    have h := flat_current_linear_combination (-1) hP'F hgTF.
    by rewrite scaleN1r addrC in h.
  have hTback : PushYX f hfL gT hgTF = T.
    rewrite -(@current_flat_lipschitz_pushforward_composition R h2 n m n m
      FullX FullY FullX hFullX hFullY hFullX g f hImX hImY hgL hfL T hT).
    have hIdLocal := @flat_box_affine_local R n n (fun x => x)
      (linear_affine_map idfun).
    rewrite -[RHS](@current_flat_lipschitz_identity_pushforward R h2 n m
      FullX hFullX hImX hIdLocal T hT).
    apply: current_flat_lipschitz_support_agreement=> x hx.
    have [y hy] := (hfA x).2 (hTA x hx).
    by rewrite -hy hgf.
  rewrite -hTback -(@current_flat_lipschitz_pushforward_subtract R h2 m n m
    FullY FullX hFullY hFullX f hImY hfL gT P' hgTF hP'F hDF).
  have [K'' hK''] := hDF.
  have hfin : (MY (gT - P') < +oo)%E := lt_trans hgP (ltry _).
  have hImg := (@CurrentFlatLipschitzPushforward.laws R h2 m n m FullY FullX
    hFullY hFullX f hImY hfL (gT - P') hDF).2 K'' hK''.
  have hLip : @is_metric_lipschitz_bound R YT XT
      (smooth_compact_carrier K'') f 1.
    split=> [|x y _ _]; first exact: ler01.
    by rewrite !real_norm_metric_distanceE hfiso mul1r.
  apply: le_lt_trans (@current_flat_lipschitz_image_mass_bound R h2 m n m
    FullY FullX hFullY hFullX f hImY hfL K'' (gT - P') _ 1 hK'' hfin hImg
    hLip) _.
  by rewrite expr1n mul1e.
- move=> x hx.
  have [y hy <-] := current_flat_lipschitz_pushforward_support hx.
  have hfb : f (g b) = b.
    by have [z hz] := (hfA b).2 hAb; rewrite -hz hgf.
  rewrite -hfb hfiso.
  have := @straightening_tube_ball_bound R m _ (g b) (s + eta / 2) (eta / 2)
    (fun z hz => hz) y (hP'S y hy).
  by rewrite -addrA -splitr.
Qed.
End PolyhedralStraighteningPlane.
