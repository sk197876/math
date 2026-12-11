(** Federer (1969), 4.2.17, p. 415: "Since dmn f contains only finitely
    many cubes mu_eps[W'(z)], Phi_1 is N compact".  The chains P of the
    deformation theorem 4.2.9, p. 406, lie in the dilated skeletons
    mu_eps[W'_m], and those with support in a fixed compact set D are
    linear combinations sum_j r_j Y_j of finitely many fixed normal
    currents Y_j.  The coefficients are bounded in terms of M(P).
    For m = k + 1 > 0 the image of P under mu_(1/eps) (4.1.14, p. 371)
    is a normal current in W'_m with boundary in W'_(m-1), hence a linear
    combination of the oriented cubes of 4.2.5, p. 402, meeting the
    compact set mu_(1/eps)[D]; its restriction to the open cube about
    the centre z_j of the j-th cube is r_j times that cube (4.2.3,
    p. 399), so |r_j| 2^m <= M(mu_(1/eps)# P) <= eps^(-m) M(P).  Here
    Y_j is the image under mu_eps of the j-th oriented cube.
    For m = 0 the chain P is a combination of the point masses
    delta_(eps z) with z in Z^n_0 and eps z in D (4.2.5, p. 402), and
    |r_j| <= M(P) by evaluation on test functions which vanish at all but
    one of these points (4.1.7, p. 358). *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  functions classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity InnerNorm HilbertFormCompactness
  InnerMetric GrassmannAbbreviations EuclideanInnerProduct AffineMaps
  LipschitzUP SmoothCompactSet CurrentDomain CurrentSpaces CurrentBoundary
  CurrentBoundarySupport CurrentSupportGeometry CurrentAboveDimension
  CurrentPointEvaluation AlternatingZero CurrentGlobalComassSealed
  CurrentGlobalComassBound CurrentMassSealed CurrentMassBasic
  CurrentMassFiniteAlgebra CurrentFinitePointTestBasis CurrentDirac
  DiracCurrentBounds FlatCurrentsUP NormalCurrentsUP IntegralCurrentClassesUP
  IntegralCurrentInclusions IntegralCurrentUnionInclusions
  CurrentLocallyFlatBoundary CurrentLipschitzCompactImage
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzPushforwardBoundary CurrentFlatLipschitzFiniteSum
  CurrentNormalLipschitzMassBound CurrentDilation EuclideanOpenBoxMeasurability
  EuclideanOpenCoordinateBoxUP FlatBoxRigidityBox FlatBoxRigidityAffine
  CubicalSkeleton CubicalSkeletonTopology CubicalRetractionGeometry
  CubicalSkeletonCurrentChart
  CubicalSkeletonCurrentCover CubicalSkeletonCurrentCube
  CubicalSkeletonCurrentSpan CubicalSkeletonCurrentPoint
  IntegralIsoperimetricCubeGap IntegralIsoperimetricDilation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FlatCompactnessCubes.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables k n : nat.
Local Notation m := k.+1.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation FullX := (fun _ : X => True).
Local Notation hFullX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C j := (@current_space R h2 n FullX hFullX j).
Local Notation DT j := (@current_test_space R h2 n FullX hFullX j).
Local Notation spt j := (@current_support R h2 n FullX hFullX j).
Local Notation tspt j := (@current_test_support R h2 n j FullX hFullX).
Local Notation bd j := (@current_boundary R h2 n j FullX hFullX).
Local Notation M j := (@CurrentMass.value R h2 n j FullX hFullX).
Local Notation action j := (@current_value R h2 n FullX hFullX j).
Local Notation W := (@cubical_unit_box R m).
Local Notation hW := (@cubical_unit_box_coordinate R m).
Local Notation hWm := (open_coordinate_box_measurable hW).
Local Notation Q z := (@cubical_oriented_cube R h2 k n z).
Local Notation mu e := (@current_dilation_map R n e).
Local Notation hImage := (fun (x : X) (_ : True) => Logic.I).
Local Notation hLocal e :=
  (@flat_box_affine_local R n n (mu e) (isoperimetric_dilation_affine e)).
Local Notation Push j e :=
  (@CurrentFlatLipschitzPushforward.value R h2 n n j FullX FullX hFullX
    hFullX (mu e) hImage (hLocal e)).

(** Source for [flat_compactness_skeleton_span]: Federer 4.2.17, p. 415,
    "dmn f contains only finitely many cubes mu_eps[W'(z)], Phi_1 is N
    compact", at scale eps = 1: the finitely many oriented cubes of 4.2.5,
    p. 402, which meet a compact set D span every normal current T with
    spt T in W'_m n D and spt boundary T in W'_(m-1), and the
    coefficients satisfy |r_j| <= M(T) (4.2.3, p. 399). *)
Lemma flat_compactness_skeleton_span (D : set X) : @compact XT D ->
  exists q (e : 'I_q -> X), (forall j, cubical_lattice n m (e j)) /\
  forall T : C m, is_normal_current T -> spt m T `<=` cubical_skeleton n m ->
    spt k (bd k T) `<=` cubical_skeleton n k -> spt m T `<=` D ->
    exists r : 'I_q -> R, T = \sum_j r j *: Q (e j) /\
      forall j, (`|r j|%:E <= M m T)%E.
Proof.
move=> hD.
have [q [e [he [hl hcov]]]] := cubical_closed_cells_enumeration m hD.
exists q, e; split=> // T hN hS hB hTD.
have [hFlat hMass] := normal_current_flat_finite_mass hN.
have [hmn|hnm] := leqP m n; last first.
  have hT0 : T = 0 by exact: current_above_dimension.
  exists (fun _ => 0); split.
    by rewrite hT0 big1 // => j _; rewrite scale0r.
  by move=> j; rewrite normr0; exact: current_mass_nonnegative.
pose L (j : 'I_q) : Y -> X := cubical_cube_chart (e j).
pose hL j := @cubical_cube_chart_affine R n m (e j).
have hInj j : injective (L j) := cubical_cube_chart_injective (hl j).
have hDisj := cubical_cube_charts_disjoint he hl.
have hSupp : spt m T `<=` \bigcup_j L j @` @closure YT W.
  move=> x hx; have [z hz hzx] := cubical_skeleton_closed_cells hmn (hS x hx).
  have [j hj] := hcov z hz (ex_intro _ x (conj (hTD x hx) hzx)).
  exists j=> //; rewrite /L hj cubical_unit_box_closure.
  by rewrite (cubical_cube_chart_closed_image hz).
have hBd : spt k (bd k T) `<=` \bigcup_j L j @` (@closure YT W `\` W).
  move=> x hx; have hxT := current_boundary_support_subset hx.
  have [z hz hzx] := cubical_skeleton_frontier_cells hmn (hB x hx).
  have [j hj] := hcov z hz (ex_intro _ x (conj (hTD x hxT) hzx.1)).
  exists j=> //; rewrite /L hj cubical_unit_box_closure.
  by rewrite (cubical_cube_chart_frontier hz).
have [r hr] := federer_4_2_3_3 hW hWm hL hInj hDisj hFlat hMass hSupp hBd.
have hT : T = \sum_j r j *: Q (e j) := hr.
exists r; split=> // j0.
have hAgree : forall phi : DT m, tspt m phi `<=` cubical_open_cube (e j0) ->
    action m T phi = r j0 * action m (Q (e j0)) phi.
  move=> phi hphi; rewrite hT current_value_finite_sum (bigD1 j0) //=.
  rewrite big1 ?addr0; first by rewrite current_value_scale.
  move=> j hj; rewrite current_value_scale.
  rewrite (cubical_oriented_cube_test_zero (hl j0) (hl j) _ hphi) ?mulr0 //.
  by apply: contra hj=> /eqP /he ->.
have hBound := cubical_open_cube_restriction_mass (hl j0) hFlat hMass hS
  hAgree.
have hCube := cubical_oriented_cube_mass_lower h2 (hl j0).
have [a [ha0 hQa]] := current_finite_mass_value
  (normal_current_is_flat_finite_mass
    (cubical_oriented_cube_normal h2 (hl j0)).1).2.
rewrite hQa -EFinM in hBound; rewrite hQa lee_fin in hCube.
apply: le_trans hBound; rewrite lee_fin.
have h12 : (1 : R) <= 2 by lra.
have h1 : 1 <= a := le_trans (exprn_ege1 m h12) hCube.
have := ler_wpM2l (normr_ge0 (r j0)) h1.
by rewrite mulr1.
Qed.

(** Source for [flat_compactness_dilated_span]: Federer 4.2.17, p. 415,
    "dmn f contains only finitely many cubes mu_eps[W'(z)], Phi_1 is N
    compact": for eps > 0 and a compact set D there are finitely many
    normal currents Y_j, the images under mu_eps (4.2.8, p. 405) of
    oriented cubes of 4.2.5, p. 402, which span every normal current P
    with spt P in mu_eps[W'_m] n D and spt boundary P in
    mu_eps[W'_(m-1)]; the coefficients satisfy
    |r_j| <= eps^(-m) M(P), by 4.1.14, p. 371. *)
Lemma flat_compactness_dilated_span (D : smooth_compact_set hNX FullX)
    (eps : R) : 0 < eps ->
  exists q (Yc : 'I_q -> C m), (forall j, is_normal_current (Yc j)) /\
  forall P : C m, is_normal_current P ->
    spt m P `<=` [set eps *: x | x in cubical_skeleton n m] ->
    spt k (bd k P) `<=` [set eps *: x | x in cubical_skeleton n k] ->
    spt m P `<=` smooth_compact_carrier D ->
    exists r : 'I_q -> R, P = \sum_j r j *: Yc j /\
      forall j, (`|r j|%:E <= (eps^-1 ^+ m)%:E * M m P)%E.
Proof.
move=> heps.
have hinv : 0 < eps^-1 by rewrite invr_gt0.
pose DD := @current_lipschitz_compact_image R n n FullX FullX hFullX
  (mu eps^-1) hImage (hLocal eps^-1) D.
have [q [e [hl hspan]]] :=
  flat_compactness_skeleton_span (smooth_compact_is_compact DD).
have hQF j : @is_flat_current R h2 n m FullX hFullX (Q (e j)) :=
  (normal_current_is_flat_finite_mass
    (cubical_oriented_cube_normal h2 (hl j)).1).1.
exists q, (fun j => Push m eps (Q (e j)) (hQF j)); split.
  move=> j; apply: current_flat_lipschitz_pushforward_normal.
  exact: (cubical_oriented_cube_normal h2 (hl j)).1.
move=> P hN hS hB hD.
have [hP hPM] := normal_current_is_flat_finite_mass hN.
have hBP : @is_flat_current R h2 n k FullX hFullX (bd k P) :=
  flat_current_boundary hP.
pose P' := Push m eps^-1 P hP.
have hP'N : is_normal_current P' :=
  @current_flat_lipschitz_pushforward_normal R h2 n n m FullX FullX hFullX
    hFullX (mu eps^-1) hImage (hLocal eps^-1) P hP hN.
have hBack j' x : (exists2 y, cubical_skeleton n j' y & eps *: y = x) ->
    cubical_skeleton n j' (mu eps^-1 x).
  case=> y hy <-; rewrite current_dilation_mapE scalerA mulVf ?scale1r //.
  by rewrite gt_eqF.
have hS' : spt m P' `<=` cubical_skeleton n m.
  move=> y /current_flat_lipschitz_pushforward_support [x hx <-].
  exact: hBack m x (hS x hx).
have hB' : spt k (bd k P') `<=` cubical_skeleton n k.
  rewrite (@current_flat_lipschitz_pushforward_boundary R h2 n n k FullX
    FullX hFullX hFullX (mu eps^-1) hImage (hLocal eps^-1) P hP hBP).
  move=> y /current_flat_lipschitz_pushforward_support [x hx <-].
  exact: hBack k x (hB x hx).
have hD' : spt m P' `<=` smooth_compact_carrier DD.
  move=> y /current_flat_lipschitz_pushforward_support [x hx <-].
  by rewrite current_lipschitz_compact_image_carrier; exists x; first exact: hD.
have [r [hr hrb]] := hspan P' hP'N hS' hB' hD'.
exists r; split.
  have hP'F : @is_flat_current R h2 n m FullX hFullX P' :=
    proj1 (@CurrentFlatLipschitzPushforward.laws R h2 n n m FullX FullX
      hFullX hFullX (mu eps^-1) hImage (hLocal eps^-1) P hP).
  have hSum : @is_flat_current R h2 n m FullX hFullX
      (\sum_j r j *: Q (e j)) by rewrite -hr.
  have e1 := isoperimetric_dilation_inverse hP heps.
  have e2 := @current_flat_lipschitz_pushforward_congruence R h2 n n m FullX
    FullX hFullX hFullX (mu eps) hImage (hLocal eps) _ _
    (proj1 (@CurrentFlatLipschitzPushforward.laws R h2 n n m FullX FullX
      hFullX hFullX (mu eps^-1) hImage (hLocal eps^-1) P hP)) hSum hr.
  have e3 := @current_flat_lipschitz_weighted_sum R h2 n n m FullX FullX
    hFullX hFullX (mu eps) hImage (hLocal eps) q r (fun j => Q (e j)) hQF
    hSum.
  exact: (etrans (esym e1) (etrans e2 e3)).
move=> j; apply: le_trans (hrb j) _.
have [J hJ] := hP.
have hImg := (@CurrentFlatLipschitzPushforward.laws R h2 n n m FullX FullX
  hFullX hFullX (mu eps^-1) hImage (hLocal eps^-1) P hP).2 J hJ.
exact: (@current_flat_lipschitz_image_mass_bound R h2 n n m FullX FullX
  hFullX hFullX (mu eps^-1) hImage (hLocal eps^-1) J P _ _ hJ hPM hImg
  (isoperimetric_dilation_lipschitz _ (ltW hinv))).
Qed.

End FlatCompactnessCubes.

Section FlatCompactnessPoints.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation FullX := (fun _ : X => True).
Local Notation hFullX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n FullX hFullX 0%N).
Local Notation spt := (@current_support R h2 n FullX hFullX 0%N).
Local Notation M := (@CurrentMass.value R h2 n 0%N FullX hFullX).
Local Notation ev := (@current_test_value R h2 n FullX hFullX 0%N).
Local Notation action := (@current_value R h2 n FullX hFullX 0%N).
Local Notation delta := (@dirac_current R h2 n FullX hFullX).
Local Notation mu e := (@current_dilation_map R n e).
Local Notation hImage := (fun (x : X) (_ : True) => Logic.I).
Local Notation hLocal e :=
  (@flat_box_affine_local R n n (mu e) (isoperimetric_dilation_affine e)).

(** Source for [flat_compactness_point_span]: Federer 4.2.17, p. 415,
    "Phi_1 is N compact", in case m = 0: for eps > 0 and a compact set D
    there are finitely many point masses Y_j = delta_(eps z_j), z_j in
    Z^n_0, which span every normal current P with spt P in
    mu_eps[W'_0] n D (4.2.5, p. 402), with coefficients |r_j| <= M(P)
    (4.1.7, p. 358). *)
Lemma flat_compactness_point_span (D : smooth_compact_set hNX FullX)
    (eps : R) : 0 < eps ->
  exists q (Yc : 'I_q -> C), (forall j, is_normal_current (Yc j)) /\
  forall P : C, is_normal_current P ->
    spt P `<=` [set eps *: x | x in cubical_skeleton n 0] ->
    spt P `<=` smooth_compact_carrier D ->
    exists r : 'I_q -> R, P = \sum_j r j *: Yc j /\
      forall j, (`|r j|%:E <= M P)%E.
Proof.
move=> heps.
have hne : eps != 0 by rewrite gt_eqF.
pose DD := @current_lipschitz_compact_image R n n FullX FullX hFullX
  (mu eps^-1) hImage (hLocal eps^-1) D.
have [q [e [he [hl hcov]]]] :=
  cubical_closed_cells_enumeration 0 (smooth_compact_is_compact DD).
pose x j : X := eps *: e j.
have hx : injective x.
  move=> i j h; apply: he.
  have := congr1 ( *:%R eps^-1) h.
  by rewrite /x !scalerA mulVf // !scale1r.
exists q, (fun j => delta (x j)); split.
  by move=> j; exact: (@dirac_current_normal R h2 n FullX hFullX (x j)).
move=> P hN hS hD.
have hcov' : forall y, spt P y -> exists j, x j = y.
  move=> y hy.
  have [z hz hzy] := hS y hy.
  have hzl : cubical_lattice n 0 z := (cubical_skeleton0P z).1 hz.
  have hzD : smooth_compact_carrier DD z.
    rewrite current_lipschitz_compact_image_carrier; exists y.
      exact: hD y hy.
    by rewrite -hzy current_dilation_mapE scalerA mulVf // scale1r.
  have hzz : cubical_closed_cell z z.
    by move=> i; case: ifP=> _ //; rewrite subrr normr0 ler01.
  have [j hj] := hcov z hzl (ex_intro _ z (conj hzD hzz)).
  by exists j; rewrite /x hj.
have [r hr] := cubical_point_decomposition hN hx hcov'.
exists r; split=> // j0.
pose H : {fset X} := [fset x j | j : 'I_q]%fset.
have hHU : forall y, y \in H -> FullX y := fun _ _ => Logic.I.
have [gamma [hCoord hComass]] :=
  @current_finite_point_test_basis_exists R h2 n FullX hFullX H hHU.
have hmem j : x j \in H by apply/imfsetP; exists j.
pose i0 : H := [` hmem j0]%fset.
have hUnit : (@CurrentGlobalComass.value R h2 n 0%N FullX (ev (gamma i0))
    <= 1)%E.
  exact: (@current_global_comass_bound R h2 n 0%N FullX (ev (gamma i0)) 1).2
    (hComass i0).
have hAbs := @current_mass_unit_absolute R h2 n 0%N FullX hFullX P
  (gamma i0) hUnit.
suff hAct : action P (gamma i0) = r j0 by rewrite -hAct.
have hVal j : action (delta (x j)) (gamma i0) = if j == j0 then 1 else 0.
  rewrite dirac_current_evaluation.
  change (zero_form_value (ev (gamma i0) (val [` hmem j]%fset)) =
    if j == j0 then 1 else 0).
  rewrite hCoord.
  have -> : (i0 == [` hmem j]%fset) = (j == j0).
    apply/eqP/eqP=> [h|->] //.
    by apply: hx; have := congr1 val h.
  by [].
rewrite hr current_value_finite_sum (bigD1 j0) //= big1 ?addr0.
  by rewrite current_value_scale hVal eqxx mulr1.
by move=> j hj; rewrite current_value_scale hVal (negbTE hj) mulr0.
Qed.

End FlatCompactnessPoints.
