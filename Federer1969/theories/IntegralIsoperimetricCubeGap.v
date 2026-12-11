(** Federer (1969), 4.2.10, p. 408: the step "P = 0" of the proof of the
    isoperimetric inequality, which rests on 4.2.5, p. 402.  For m > 0 an
    integral current T of R^n with spt T in W'_m and spt boundary T in
    W'_(m-1) is an integer combination sum_j r_j Q_j of distinct oriented
    cubes Q_j = L_(z_j)#(E^m restricted (-1,1)^m) (4.2.5 with 4.2.3).
    On the open cube {x : |x_i - z_i| < 1 for every i} around z = z_j
    only Q_j acts, so the restriction of T to this open set is r_j Q_j
    (4.1.7 and the first proposition of 4.2.3, p. 399); moreover
    M(Q_j) >= L^m((-1,1)^m) = 2^m by 4.1.14, p. 371, applied to the
    projection onto the coordinates i with z_i even.  Hence
    M(T) >= 2^m whenever T <> 0. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity InnerNorm HilbertFormCompactness
  InnerMetric
  GrassmannAbbreviations EuclideanInnerProduct AffineMaps LipschitzUP
  TopologicalBorel IsotropyGroupTopology SmoothCompactSet CurrentDomain
  CurrentSpaces CurrentBoundary CurrentBoundarySupport CurrentSupportGeometry
  CurrentSupportLinearUnion CurrentAboveDimension CurrentSupportAgreement
  CurrentPointEvaluation CurrentWholeSupportClosed
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentMassSealed
  CurrentMassBasic CurrentMassRepresentation CurrentFiniteMassRepresentation
  CurrentFiniteMassTriangle CurrentFiniteMassHomogeneity CurrentZeroMass
  CurrentMeasurableRestriction CurrentMeasurableRestrictionVariation
  CurrentSlicesUP CurrentSliceFlatLength FlatCurrentsUP FlatCurrentUnion
  NormalCurrentsUP IntegralCurrentClassesUP IntegralCurrentInclusions
  IntegralCurrentUnionInclusions DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MeasureUP MeasureBasic
  HausdorffMeasure ClassOneDomainNullImage EuclideanHausdorffLebesgue
  EuclideanAffineSmooth NormClassOneUP EuclideanLebesgueDimensions
  EuclideanOpenBoxMeasurability EuclideanOpenCoordinateBoxUP
  EuclideanOpenCoordinateBoxMeasure ClosedCoordinateBoxGeometry
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzComposition
  CurrentFlatIdentityPushforward CurrentFlatLipschitzSupportAgreement
  CurrentNormalLipschitzMassBound CompactSummableMultivectorDensity
  CurrentBoundedCharacteristicCurrent EuclideanCharacteristicRestriction
  FlatBoxRigidityNull FlatBoxRigidityBox FlatBoxRigiditySpace
  FlatBoxRigidityProduct FlatBoxRigidityAffine
  FlatBoxRigidityAffineIndependence FlatBoxRigidityAffineInteger
  ExteriorIndices LambdaComplements CubicalSkeletonParity CubicalSkeleton
  CubicalSkeletonTopology CubicalRetractionGeometry
  CubicalSkeletonCurrentChart CubicalSkeletonCurrentCover
  CubicalSkeletonCurrentCube CubicalSkeletonCurrentFrame
  CubicalSkeletonCurrentCell CubicalSkeletonCurrentSpan.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CubicalOpenCubeGeometry.
Variable R : realType.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Implicit Types (x z w : X).

(** Source for [cubical_cell_open_cube]: supporting lemma; the cube W'(z)
    lies in the open cube {x : |x_i - z_i| < 1 for i = 1, ..., n}, by the
    definition of W'(z) in Federer 4.2.5, p. 402; used for 4.2.10, p. 408. *)
Lemma cubical_cell_open_cube z : cubical_cell z `<=` cubical_open_cube z.
Proof.
move=> x hx i; have := hx i; case: ifP=> _ // ->.
by rewrite subrr normr0 ltr01.
Qed.

(** Source for [cubical_open_cube_skeleton_cell]: supporting lemma; for z in
    Z^n_m the skeleton W'_m meets the open cube {x : |x_i - z_i| < 1 for
    i = 1, ..., n} only in W'(z), Federer 4.2.5, p. 402 (W'_m is the union
    of the cubes W'(w) with w in Z^n_j, j <= m); used for 4.2.10, p. 408. *)
Lemma cubical_open_cube_skeleton_cell z : cubical_lattice n m z ->
  cubical_open_cube z `&` cubical_skeleton n m `<=` cubical_cell z.
Proof.
move=> hz x [hxz [w [j hjm hw] hxw]].
have [hzi _] := cubical_lattice_integer hz.
have hsub : [pred i | cubical_odd (w i)] \subset
    [pred i | cubical_odd (z i)].
  apply/fintype.subsetP=> i; rewrite !inE=> hwo.
  have := hxw i; rewrite (negbTE (cubical_odd_even hwo))=> e.
  have := cubical_int_parity (hzi i); case/orP=> // hze.
  have := cubical_even_odd_far hze hwo; have := hxz i.
  rewrite e distrC; lra.
have hcard : #|[pred i | cubical_odd (w i)]| =
    #|[pred i | cubical_odd (z i)]|.
  apply/eqP; rewrite eqn_leq (subset_leq_card hsub) /=.
  by have [_ ->] := hw; have [_ ->] := hz; exact: leq_sub2l.
have heq := subset_cardP hcard hsub.
move=> i; have := hxz i; case: ifP=> hze // hxi.
have hzo : cubical_odd (z i).
  by have := cubical_int_parity (hzi i); rewrite hze.
have hwo : cubical_odd (w i).
  by have := heq i; rewrite !inE hzo=> ->.
have := hxw i; rewrite (negbTE (cubical_odd_even hwo))=> e.
rewrite e; rewrite e in hxi.
by apply: cubical_odd_near_eq=> //; lra.
Qed.

(** Source for [cubical_closed_cell_open_cube]: supporting lemma; for distinct
    z, w in Z^n_m the closed cube Clos W'(w) does not meet the open cube
    {x : |x_i - z_i| < 1 for i = 1, ..., n}, by 4.2.6, p. 402
    (Clos W'(w) is the closure of W'(w)) and 4.2.5, p. 402; used for
    4.2.10, p. 408. *)
Lemma cubical_closed_cell_open_cube z w : cubical_lattice n m z ->
  cubical_lattice n m w -> w != z ->
  cubical_closed_cell w `&` cubical_open_cube z = set0.
Proof.
move=> hz hw hwz; apply/seteqP; split=> // x [hxw hxz].
rewrite -federer_4_2_6_cell_closure in hxw.
have hG : @open XT (cubical_open_cube z) by exact: cubical_open_cube_open.
have [y [hyw hyz]] := hxw _ (open_nbhs_nbhs (conj hG hxz)).
have hyS : cubical_skeleton n m y by exists w=> //; exists m.
have hyz' := cubical_open_cube_skeleton_cell hz (conj hyz hyS).
have e := cubical_cell_centre_unique (cubical_lattice_integer hz).1
  (cubical_lattice_integer hw).1 hyz' hyw.
by move: hwz; rewrite e eqxx.
Qed.

End CubicalOpenCubeGeometry.

Section CubicalCubeProjection.
Variable R : realType.
Variables k n : nat.
Local Notation m := k.+1.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).

(** Source for [cubical_cube_projection]: definition; for lambda in
    Lambda(n,m) with im lambda = {i : z_i is even} the affine map
    x -> (x_(lambda(1)) - z_(lambda(1)), ..., x_(lambda(m)) - z_(lambda(m)))
    of R^n onto R^m, a left inverse of the chart L_z of the cube W'(z) of
    Federer 4.2.5, p. 402; supporting the bound M(Q) >= 2^m used in
    4.2.10, p. 408. *)
Definition cubical_cube_projection (z : X) (lam : Lambda n m) (x : X) : Y :=
  [ffun j : 'I_m => x (tnth (val lam) j) - z (tnth (val lam) j)].

(** Source for [cubical_cube_projection_affine]: supporting lemma; the
    projection is an affine map, as needed for 4.1.14, p. 371, in the
    proof of 4.2.10, p. 408. *)
Lemma cubical_cube_projection_affine z lam :
  is_affine_map (cubical_cube_projection z lam).
Proof.
move=> v w a b hab; apply/ffunP=> j; rewrite !ffunE /GRing.scale /=.
have -> : b = 1 - a by rewrite -hab addrAC subrr add0r.
by ring.
Qed.

(** Source for [cubical_cube_projection_lipschitz]: supporting lemma; the
    projection has Lipschitz constant 1 (Federer 2.2.7, p. 64), because
    lambda is univalent; used with 4.1.14, p. 371, in 4.2.10, p. 408. *)
Lemma cubical_cube_projection_lipschitz z lam (A : set X) :
  @is_metric_lipschitz_bound R XT YT A (cubical_cube_projection z lam) 1.
Proof.
split=> [|x y _ _]; first exact: ler01.
rewrite !real_norm_metric_distanceE mul1r.
pose g := tnth (val lam).
have hg : injective g.
  by move=> i j /eqP; rewrite /g cubical_lambda_uniq_eq=> /eqP.
set v := _ - _; set w := x - y.
have hv : v = [ffun j : 'I_m => w (g j)].
  by apply/ffunP=> j; rewrite /v /w !ffunE; lra.
have hv0 := @inner_norm_nonnegative R Y _ (@euclidean_inner_productP R m) v.
have hw0 := @inner_norm_nonnegative R X _ (@euclidean_inner_productP R n) w.
rewrite -ler_sqr ?nnegrE // !inner_norm_sqr /euclidean_inner_product hv.
under eq_bigr do rewrite ffunE.
have hF i : 0 <= w i * w i by rewrite -expr2 sqr_ge0.
have hA : \sum_(j < m) w (g j) * w (g j) =
    \sum_(i in g @: [set: 'I_m]) w i * w i.
  rewrite (big_imset _ (in2W hg)) /=.
  by apply: eq_bigl=> j; rewrite in_setT.
rewrite hA [X in _ <= X](bigID [in g @: [set: 'I_m]]) /= lerDl.
exact: sumr_ge0.
Qed.

(** Source for [cubical_cube_projection_chart]: supporting lemma; the
    projection is a left inverse of the chart L_z, since
    L_z(u)_(lambda(j)) = z_(lambda(j)) + u_j, Federer 4.2.5, p. 402; used
    for 4.2.10, p. 408. *)
Lemma cubical_cube_projection_chart (z : X) (lam : Lambda n m) :
  cubical_lattice n m z ->
  (forall i : 'I_n, (i \in val lam) = cubical_even (z i)) ->
  forall u, cubical_cube_projection z lam (cubical_cube_chart z u) = u.
Proof.
move=> hz hlam u; apply/ffunP=> j; rewrite ffunE.
rewrite (cubical_cube_chart_nth hz u (cubical_lambda_nth hlam j)).
by rewrite addrC addKr.
Qed.

End CubicalCubeProjection.

Section CubicalCubeCurrents.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables k n : nat.
Local Notation m := k.+1.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation FullX := (fun _ : X => True).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation hFullY := (fun (y : Y) (_ : True) =>
  @norm_full_domain_interior R Y NY y).
Local Notation UT := (current_domain R n FullX).
Local Notation C j := (@current_space R h2 n FullX hFullX j).
Local Notation DT j := (@current_test_space R h2 n FullX hFullX j).
Local Notation spt j := (@current_support R h2 n FullX hFullX j).
Local Notation tspt j := (@current_test_support R h2 n j FullX hFullX).
Local Notation bd j := (@current_boundary R h2 n j FullX hFullX).
Local Notation M j := (@CurrentMass.value R h2 n j FullX hFullX).
Local Notation MY := (@CurrentMass.value R h2 m m FullY hFullY).
Local Notation action j := (@current_value R h2 n FullX hFullX j).
Local Notation W := (@cubical_unit_box R m).
Local Notation hW := (@cubical_unit_box_coordinate R m).
Local Notation hWm := (open_coordinate_box_measurable hW).
Local Notation Q z := (@cubical_oriented_cube R h2 k n z).
Local Notation Q0 := (@euclidean_fundamental_restricted_current R h2 m W hWm).
Local Notation H := (@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R n)) m).

(** Source for [cubical_cell_frontier_hausdorff_null]: supporting lemma;
    H^m(Clos W'(z) ~ W'(z)) = 0 for z in Z^n_m, because
    Clos W'(z) ~ W'(z) = L_z(Clos W ~ W) with W = (-1,1)^m and
    L^m(Clos W ~ W) = 0, Federer 4.2.5, p. 402, with 3.2.3, p. 243, and
    2.10.35, p. 197; used for 4.2.10, p. 408, through the first
    proposition of 4.2.3, p. 399. *)
Lemma cubical_cell_frontier_hausdorff_null (z : X) :
  cubical_lattice n m z -> H (cubical_closed_cell z `\` cubical_cell z) = 0%E.
Proof.
move=> hz.
rewrite -(cubical_cube_chart_frontier hz) -cubical_unit_box_closure.
have hOne := (@norm_class_firstP R Y X NY NX hNY hNX FullY
  (cubical_cube_chart z)).1 (@euclidean_affine_map_smooth R m n FullY hFullY
  _ (cubical_cube_chart_affine z) 1%N).
apply: (@class_one_domain_hausdorff_null_image R m n m FullY
  (@closure YT W `\` W) _ hOne (fun _ _ => Logic.I)).
rewrite (euclidean_hausdorff_spherical_lebesgue _).1.
rewrite (proper_coordinate_box_closure hW).
exact: proper_coordinate_box_null_boundary hW.
Qed.

(** Source for [cubical_unit_box_current_mass]: supporting lemma;
    M(E^m restricted W) = L^m(W) = 2^m for W = (-1,1)^m, Federer 4.1.7,
    p. 358, 4.1.8, p. 362, and 4.1.26, p. 384; used for 4.2.10, p. 408. *)
Lemma cubical_unit_box_current_mass : MY Q0 = (2 ^+ m)%:E.
Proof.
rewrite -euclidean_characteristic_current_restriction.
have [xi [_ [hCurrent hSize]]] := @current_bounded_characteristic_current_exists
  R h2 m W hWm (@cubical_unit_box_bounded R k).
rewrite -hCurrent compact_summable_multivector_current_mass hSize.
rewrite (open_coordinate_box_volume hW) /=; congr (_%:E).
rewrite (eq_bigr (fun _ => 2)) ?prodr_const ?card_ord // => i _.
by rewrite !ffunE; lra.
Qed.

(** Source for [cubical_oriented_cube_mass_lower]: supporting lemma;
    M(L_z#(E^m restricted W)) >= 2^m for z in Z^n_m, because p#L_z# =
    (p o L_z)# = identity for the projection p of Lipschitz constant 1
    (4.1.14, p. 371, and 4.1.15, p. 372) and M(E^m restricted W) = 2^m;
    used for the conclusion P = 0 in Federer 4.2.10, p. 408. *)
Lemma cubical_oriented_cube_mass_lower (z : X) :
  cubical_lattice n m z -> ((2 ^+ m)%:E <= M m (Q z))%E.
Proof.
move=> hz.
have [lam hlamS] := cubical_lambda_exists hz.
have hlam := cubical_lambda_set_mem hlamS.
pose p := cubical_cube_projection z lam.
have hp : is_affine_map p := cubical_cube_projection_affine z lam.
pose L : Y -> X := cubical_cube_chart z.
have hpL : forall u, p (L u) = u := cubical_cube_projection_chart hz hlam.
pose hpLocal := @flat_box_affine_local R n m p hp.
pose hLLocal := @flat_box_affine_local R m n L (cubical_cube_chart_affine z).
pose hPImage (x : X) (_ : FullX x) : FullY (p x) := Logic.I.
pose hLImage (y : Y) (_ : FullY y) : FullX (L y) := Logic.I.
pose hIdImage (y : Y) (_ : FullY y) : FullY y := Logic.I.
have hIdLocal := @flat_box_affine_local R m m (fun y => y)
  (linear_affine_map idfun).
pose hQFlat := proj1 (@flat_box_product_space R h2 k _ _ W hW hWm).
pose hLaws := @CurrentFlatLipschitzPushforward.laws R h2 m n m FullY FullX
  hFullY hFullX L hLImage hLLocal Q0 hQFlat.
pose B := @CurrentFlatLipschitzPushforward.value R h2 m n m FullY FullX
  hFullY hFullX L hLImage hLLocal Q0 hQFlat.
have hBdef : Q z = B by [].
pose hBF : @is_flat_current R h2 n m FullX hFullX B := hLaws.1.
have hEq : @CurrentFlatLipschitzPushforward.value R h2 n m m FullX FullY
    hFullX hFullY p hPImage hpLocal B hBF = Q0.
  rewrite -(@current_flat_lipschitz_pushforward_composition R h2 m n m m
    FullY FullX FullY hFullY hFullX hFullY L p hLImage hPImage hLLocal
    hpLocal Q0 hQFlat).
  rewrite -[RHS](@current_flat_lipschitz_identity_pushforward R h2 m m
    FullY hFullY hIdImage hIdLocal Q0 hQFlat).
  apply: current_flat_lipschitz_support_agreement=> y _.
  exact: hpL.
have [K hK] := hBF.
have hImg := (@CurrentFlatLipschitzPushforward.laws R h2 n m m FullX FullY
  hFullX hFullY p hPImage hpLocal B hBF).2 K hK.
have hBM : (M m B < +oo)%E.
  by rewrite -hBdef; exact: flat_box_affine_box_image_mass.
have hLip := cubical_cube_projection_lipschitz z lam (smooth_compact_carrier K).
have hBound := @current_flat_lipschitz_image_mass_bound R h2 n m m FullX FullY
  hFullX hFullY p hPImage hpLocal K B _ 1 hK hBM hImg hLip.
rewrite hEq cubical_unit_box_current_mass expr1n mul1e in hBound.
by rewrite hBdef.
Qed.

(** Source for [cubical_oriented_cube_test_zero]: supporting lemma; for
    distinct z, w in Z^n_m the cube L_w#(E^m restricted W) annihilates every
    test whose support lies in the open cube {x : |x_i - z_i| < 1}, since
    its support lies in Clos W'(w), Federer 4.1.7, p. 356, and 4.2.5,
    p. 402; used for 4.2.10, p. 408. *)
Lemma cubical_oriented_cube_test_zero (z w : X) (phi : DT m) :
  cubical_lattice n m z -> cubical_lattice n m w -> w != z ->
  tspt m phi `<=` cubical_open_cube z -> action m (Q w) phi = 0.
Proof.
move=> hz hw hwz hphi.
apply: current_test_disjoint_support_zero=> x hx hxphi.
have hxw : cubical_closed_cell w x :=
  (cubical_oriented_cube_normal h2 hw).2 x hx.
have e := cubical_closed_cell_open_cube hz hw hwz.
have : (cubical_closed_cell w `&` cubical_open_cube z) x.
  by split=> //; exact: hphi.
by rewrite e.
Qed.

Section CubicalOpenCubeRestriction.
Variable z : X.
Hypothesis hz : cubical_lattice n m z.
Variable T : C m.
Hypothesis hFlat : @is_flat_current R h2 n m FullX hFullX T.
Hypothesis hMass : (M m T < +oo)%E.
Hypothesis hS : spt m T `<=` cubical_skeleton n m.
Variable c : R.
Hypothesis hAgree : forall phi : DT m, tspt m phi `<=` cubical_open_cube z ->
  action m T phi = c * action m (Q z) phi.

(** Source for [hT]: supporting abbreviation; a current of finite mass is
    representable by integration, Federer 4.1.7, p. 358; used for 4.2.10,
    p. 408. *)
Let hT := @current_finite_mass_representation R h2 n m FullX hFullX T hMass.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m FullX hFullX T hT).
(** Source for [A]: definition; the open cube {x : |x_i - z_i| < 1}
    around the centre z of W'(z), Federer 4.2.5, p. 402, as a subset of
    the domain of the currents; used for 4.2.10, p. 408. *)
Let A : set UT := [set y | cubical_open_cube z (set_val y)].

(** Source for [hABorel]: supporting lemma; the trace on the current domain
    of the open cube {x : |x_i - z_i| < 1} is a Borel set, Federer 2.2.1,
    p. 59; used for 4.2.10, p. 408. *)
Let hABorel : borel_set A.
Proof.
apply: open_borel_set.
have hG : @open XT (cubical_open_cube z) by exact: cubical_open_cube_open.
exact: (@continuousP UT XT set_val).1 (@set_type_val_continuous XT FullX) _ hG.
Qed.

(** Source for [hA]: supporting abbreviation; the open cube is ||T||
    measurable, Federer 2.3.2, p. 62, and 4.1.7, p. 358; used for
    4.2.10, p. 408. *)
Let hA : measure_measurable mu A :=
  @current_slice_borel_set_measurable R h2 n FullX hFullX m T hT A hABorel.
Local Notation S := (@current_measurable_restriction R h2 n m FullX hFullX
  T hT A hA).

(** Source for [hSFlat]: supporting lemma; T restricted to the open cube is
    flat, Federer 4.1.17, p. 374; used for 4.2.10, p. 408. *)
Let hSFlat : @is_flat_current R h2 n m FullX hFullX S.
Proof.
have [K hK] := hFlat; exists K.
exact: (@flat_summable_measurable_restriction_supported R h2 n m FullX hFullX
  K T hT hMass hK A hA).
Qed.

(** Source for [hSMass]: supporting lemma; M(T restricted A) = ||T||(A) <=
    M(T), Federer 4.1.7, p. 358; used for 4.2.10, p. 408. *)
Let hSMass : (M m S <= M m T)%E.
Proof.
rewrite current_measurable_restriction_mass.
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m FullX hFullX T hT)).
rewrite (@current_represented_mass_total R h2 n m FullX hFullX T hT).
exact: (@measure_mono R UT _ hm _ setT (subsetT _)).
Qed.

(** Source for [hSSupport]: supporting lemma; the support of T restricted to
    the open cube {x : |x_i - z_i| < 1} lies in Clos W'(z), since
    spt T is contained in W'_m, Federer 4.1.7, p. 356, and 4.2.5, p. 402;
    used for 4.2.10, p. 408. *)
Let hSSupport : spt m S `<=` cubical_closed_cell z.
Proof.
apply: flat_box_restriction_support_trace.
- exact: cubical_closed_cell_closed.
- exact: current_whole_support_closed.
- move=> y hAy hTy.
  have hyc := cubical_open_cube_skeleton_cell hz (conj hAy (hS hTy)).
  by move=> i; have := hyc i; case: ifP=> _ // /ltW.
Qed.

(** Source for [hRestrict]: supporting lemma; T restricted to the open cube
    {x : |x_i - z_i| < 1} equals c L_z#(E^m restricted W), by the first
    proposition of Federer 4.2.3, p. 399, since the difference is a flat
    current of finite mass supported in the H^m null set
    L_z(Clos W ~ W) of the m dimensional plane L_z(R^m); used for 4.2.10,
    p. 408. *)
Let hRestrict : S = c *: Q z.
Proof.
have hG : @open XT (cubical_open_cube z) by exact: cubical_open_cube_open.
have hQN := cubical_oriented_cube_normal h2 hz.
have [hQF hQM] := normal_current_is_flat_finite_mass hQN.1.
have hAgr : forall phi : DT m, tspt m phi `<=` cubical_open_cube z ->
    action m S phi = action m (c *: Q z) phi.
  move=> phi hphi.
  rewrite current_measurable_restriction_test_inside; last first.
    by move=> y hy; exact: hphi _ hy.
  by rewrite current_value_scale; exact: hAgree.
have hD := current_support_difference_agreement hG hAgr.
have e : S - c *: Q z = (- c) *: Q z + S by rewrite scaleNr addrC.
have hDF : @is_flat_current R h2 n m FullX hFullX (S - c *: Q z).
  rewrite e; exact: (@flat_current_linear_combination R h2 n m FullX hFullX
    (- c) (Q z) S hQF hSFlat).
have hcQ : (M m (- (c *: Q z)) < +oo)%E.
  rewrite -scaleNr current_finite_mass_homogeneous //.
  have [a [_ ->]] := current_finite_mass_value hQM.
  by rewrite -EFinM ltry.
have hDM : (M m (S - c *: Q z) < +oo)%E.
  apply: le_lt_trans (current_finite_mass_triangle
    (le_lt_trans hSMass hMass) hcQ) _.
  by rewrite lte_add_pinfty // (le_lt_trans hSMass hMass).
have hDSupp : spt m (S - c *: Q z) `<=`
    cubical_closed_cell z `\` cubical_cell z.
  move=> x hx; have hxG := (hD x hx).2.
  rewrite e in hx.
  case: (current_support_linear_union hx)=> [hxQ|hxS].
  - split; first exact: hQN.2 x hxQ.
    by move=> hxc; apply: hxG; exact: cubical_cell_open_cube hxc.
  - split; first exact: hSSupport hxS.
    by move=> hxc; apply: hxG; exact: cubical_cell_open_cube hxc.
have hH := @hausdorff_measure_is_measure R
  (inner_metric_space (@euclidean_inner_productP R n)) m.
apply/eqP; rewrite -subr_eq0; apply/eqP.
apply: (@federer_4_2_3_1 R h2 n m 1 (fun _ => cubical_cube_chart z @` setT)
  (fun _ => flat_box_affine_range_plane (cubical_cube_chart_affine z)
    (cubical_cube_chart_injective hz)) _ hDF hDM).
- apply/eqP; rewrite eq_le (measure_nonnegative hH) andbT.
  apply: le_trans (measure_mono hH hDSupp) _.
  by rewrite cubical_cell_frontier_hausdorff_null.
- move=> x /hDSupp [hxc _]; exists ord0=> //.
  rewrite -(cubical_cube_chart_closed_image hz) in hxc.
  by have [u _ <-] := hxc; exists u.
Qed.

(** Source for [cubical_open_cube_restriction_mass]: supporting lemma; if a
    flat current T of finite mass with spt T in W'_m acts on the tests
    supported in the open cube {x : |x_i - z_i| < 1} as c L_z#(E^m
    restricted W), then |c| M(L_z#(E^m restricted W)) <= M(T), Federer
    4.1.7, p. 358, and 4.2.3, p. 399; used for 4.2.10, p. 408. *)
Lemma cubical_open_cube_restriction_mass :
  (`|c|%:E * M m (Q z) <= M m T)%E.
Proof.
have hQM := (normal_current_is_flat_finite_mass
  (cubical_oriented_cube_normal h2 hz).1).2.
by rewrite -current_finite_mass_homogeneous // -hRestrict hSMass.
Qed.

End CubicalOpenCubeRestriction.

(** Source for [cubical_skeleton_integral_injective_span]: supporting
    lemma; an integral current T with spt T in W'_m and spt boundary T in
    W'_(m-1) is sum_j r_j L_(z_j)#(E^m restricted W) with integers r_j and
    distinct z_j in Z^n_m, Federer 4.2.5, p. 402 (third proposition of
    4.2.3 with its postscript, p. 400); the distinctness is used for
    4.2.10, p. 408. *)
Lemma cubical_skeleton_integral_injective_span (T : C m) :
  is_integral_current T -> spt m T `<=` cubical_skeleton n m ->
  spt k (bd k T) `<=` cubical_skeleton n k ->
  exists q (z : 'I_q -> X) (r : 'I_q -> int),
    [/\ injective z, (forall j, cubical_lattice n m (z j)) &
      T = \sum_j (r j)%:~R *: Q (z j)].
Proof.
move=> [K hK] hS hB.
have hN := (integral_current_normal_supported hK).1.
have hRect : is_rectifiable_current T.
  by exists K; exact: integral_current_is_rectifiable_supported hK.
have [hmn|hnm] := leqP m n; last first.
  exists 0%N, (fun _ => 0), (fun _ => 0); split=> [[]//|[]//|].
  by rewrite big_ord0; exact: current_above_dimension.
have [hFlat hMass] := normal_current_flat_finite_mass hN.
have [q [e [he [hl hcov]]]] := cubical_closed_cells_enumeration m hN.2.
pose L (j : 'I_q) : Y -> X := cubical_cube_chart (e j).
pose hL j := @cubical_cube_chart_affine R n m (e j).
have hInj j : injective (L j) := cubical_cube_chart_injective (hl j).
have hDisj := cubical_cube_charts_disjoint he hl.
have hSupp : spt m T `<=` \bigcup_j L j @` @closure YT W.
  move=> x hx.
  have [z hz hzx] := cubical_skeleton_closed_cells hmn (hS x hx).
  have [j hj] := hcov z hz (ex_intro _ x (conj hx hzx)).
  exists j=> //; rewrite /L hj cubical_unit_box_closure.
  by rewrite (cubical_cube_chart_closed_image hz).
have hBd : spt k (bd k T) `<=` \bigcup_j L j @` (@closure YT W `\` W).
  move=> x hx; have hxT := current_boundary_support_subset hx.
  have [z hz hzx] := cubical_skeleton_frontier_cells hmn (hB x hx).
  have [j hj] := hcov z hz (ex_intro _ x (conj hxT hzx.1)).
  exists j=> //; rewrite /L hj cubical_unit_box_closure.
  by rewrite (cubical_cube_chart_frontier hz).
have [r hr] := federer_4_2_3_3_integer_exists hW hWm hL hInj hDisj
  hFlat hMass hSupp hBd hRect.
by exists q, e, r; split.
Qed.

(** Source for [cubical_skeleton_integral_mass_gap]: supporting theorem; an
    integral current T with spt T in W'_m, spt boundary T in W'_(m-1) and
    M(T) < 2^m is zero, by 4.2.5, p. 402: some coefficient r_j <> 0 would
    give M(T) >= |r_j| 2^m >= 2^m; this is the scale one form of the
    conclusion P = 0 in Federer 4.2.10, p. 408. *)
Theorem cubical_skeleton_integral_mass_gap (T : C m) :
  is_integral_current T -> spt m T `<=` cubical_skeleton n m ->
  spt k (bd k T) `<=` cubical_skeleton n k ->
  (M m T < (2 ^+ m)%:E)%E -> T = 0.
Proof.
move=> hI hS hB hM.
have [q [z [r [hinj hz hT]]]] :=
  cubical_skeleton_integral_injective_span hI hS hB.
apply: contrapT=> hT0.
have [j0 hj0] : exists j0, r j0 != 0.
  apply: contrapT=> hNone; apply: hT0; rewrite hT big1 // => j _.
  have /eqP -> : r j == 0.
    by apply: contrapT=> hj; apply: hNone; exists j; exact/negP.
  by rewrite mulr0z scale0r.
have [hFlat hMass] :=
  normal_current_is_flat_finite_mass (integral_current_is_normal hI).
pose c : R := (r j0)%:~R.
have hAgree : forall phi : DT m, tspt m phi `<=` cubical_open_cube (z j0) ->
    action m T phi = c * action m (Q (z j0)) phi.
  move=> phi hphi; rewrite hT current_value_finite_sum (bigD1 j0) //=.
  rewrite big1 ?addr0; first by rewrite current_value_scale.
  move=> j hj; rewrite current_value_scale.
  rewrite (cubical_oriented_cube_test_zero (hz j0) (hz j) _ hphi) ?mulr0 //.
  by apply: contra hj=> /eqP /hinj ->.
have hBound := cubical_open_cube_restriction_mass (hz j0) hFlat hMass hS
  hAgree.
have hCube := cubical_oriented_cube_mass_lower (hz j0).
have [a [ha0 hQa]] := current_finite_mass_value
  (normal_current_is_flat_finite_mass
    (cubical_oriented_cube_normal h2 (hz j0)).1).2.
rewrite hQa -EFinM in hBound; rewrite hQa lee_fin in hCube.
have hc : 1 <= `|c| by rewrite /c -intr_norm ler1z -gtz0_ge1 normr_gt0.
have h1 := le_lt_trans hBound hM; rewrite lte_fin in h1.
move: (2 ^+ m : R) (`|c|) h1 hCube hc ha0 => t d h1 hCube hc ha0.
clear -h1 hCube hc ha0; nra.
Qed.

End CubicalCubeCurrents.
