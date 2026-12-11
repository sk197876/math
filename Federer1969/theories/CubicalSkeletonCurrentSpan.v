(** Federer (1969), 4.2.5, p. 402: the currents in the skeletons in
    positive dimension m = k + 1.  Proved here: the normal currents T
    with spt T in W'_m and spt (boundary T) in W'_(m-1) are exactly the
    real linear combinations of the oriented m dimensional cubes
    [H^m restricted W'(z)] wedge e_lambda with z in Z^n_m, lambda in
    Lambda(n,m) and im lambda = {i : z_i is even}; the integral currents
    with these support conditions are exactly the integer linear
    combinations of these cubes.  The proofs follow Federer's reference
    to 4.2.3: the cubes Clos W'(z) meeting the compact set spt T are
    finitely many, and their charts L_z satisfy the hypotheses of the
    third proposition of 4.2.3 and of its postscript.  This gives both
    statements first for the oriented cubes L_z#(E^m restricted W) of
    CubicalSkeletonCurrentCube.v, which
    CubicalSkeletonCurrentOrientation.v identifies with
    [H^m restricted W'(z)] wedge e_lambda. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm InnerNormInequalities
  HilbertFormCompactness InnerMetric GrassmannAbbreviations
  EuclideanInnerProduct AffineMaps TopologicalGroupUP SmoothCompactSet
  CurrentDomain CurrentSpaces CurrentBoundary CurrentBoundarySupport
  CurrentSupportGeometry CurrentSupportLinearUnion CurrentAboveDimension
  FlatCurrentsUP NormalCurrentsUP NormalCurrentLinear
  IntegralCurrentClassesUP IntegralCurrentInclusions
  IntegralCurrentUnionGroups EuclideanOpenBoxMeasurability
  EuclideanOpenCoordinateBoxUP FlatBoxRigidityAffine
  FlatBoxRigidityAffineInteger ExteriorIndices LambdaComplements
  CubicalSkeletonParity CubicalSkeleton CubicalSkeletonTopology
  CubicalSkeletonStrata CubicalSkeletonCurrentChart
  CubicalSkeletonCurrentCover CubicalSkeletonCurrentCube
  CubicalSkeletonCurrentFrame CubicalSkeletonCurrentOrientation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CubicalSkeletonCurrentSpan.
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
Local Notation spt j := (@current_support R h2 n FullX hFullX j).
Local Notation bd j := (@current_boundary R h2 n j FullX hFullX).
Local Notation W := (@cubical_unit_box R m).
Local Notation hW := (@cubical_unit_box_coordinate R m).
Local Notation hWm := (open_coordinate_box_measurable hW).
Local Notation Q z := (@cubical_oriented_cube R h2 k n z).
Implicit Types (x z : X) (T : C m).

(** Source for [span_ind]: supporting lemma; a property of m dimensional
    currents which holds for 0 and is preserved by [c S + T] holds for every
    linear combination of currents having it; used for the vectorspace generated
    by the oriented cubes, Federer 4.2.5, p. 402. *)
Let span_ind (P : C m -> Prop) q (r : 'I_q -> R) (F : 'I_q -> C m) :
  P 0 -> (forall c S T, P S -> P T -> P (c *: S + T)) ->
  (forall j, P (F j)) -> P (\sum_j r j *: F j).
Proof.
move=> h0 hlin hF; apply: (big_ind P)=> //.
  by move=> S T hS hT; rewrite -(scale1r S); exact: hlin.
by move=> j _; rewrite -(addr0 (r j *: F j)); exact: hlin.
Qed.

(** Source for [cubical_cube_span_support]: supporting lemma; a linear
    combination of oriented cubes of members of Z^n_m has its support in W'_m
    and the support of its boundary in W'_(m-1), Federer 4.2.5, p. 402. *)
Lemma cubical_cube_span_support q (z : 'I_q -> X) (r : 'I_q -> R) :
  (forall j, cubical_lattice n m (z j)) ->
  spt m (\sum_j r j *: Q (z j)) `<=` cubical_skeleton n m /\
  spt k (bd k (\sum_j r j *: Q (z j))) `<=` cubical_skeleton n k.
Proof.
move=> hz; apply: (@span_ind (fun S => spt m S `<=` cubical_skeleton n m /\
  spt k (bd k S) `<=` cubical_skeleton n k) q r (fun j => Q (z j))).
- have h0 j' : spt j' (0 : C j') `<=` set0.
    exact: (current_support_zero_subset (smooth_compact_empty hNX FullX)).
  by rewrite (lin0 (hom_linear (bd k))); split=> x /h0.
- move=> c S T [hS hbS] [hT hbT]; split=> x.
    by move=> /current_support_linear_union [/hS|/hT].
  rewrite (hom_linear (bd k) c S T).
  by move=> /current_support_linear_union [/hbS|/hbT].
- move=> j; split.
    move=> x hx; apply: (cubical_closed_cell_skeleton (hz j)).
    exact: (cubical_oriented_cube_normal h2 (hz j)).2 x hx.
  move=> x hx; apply: (cubical_closed_cell_frontier_skeleton (hz j)).
  exact: cubical_oriented_cube_boundary_support hx.
Qed.

(** Source for [cubical_cube_charts_disjoint]: supporting lemma; the charts of
    distinct cubes in Z^n_m satisfy the disjointness hypothesis L_j(W) n
    L_i(Clos W) = empty of the third proposition of 4.2.3, p. 400; Federer
    4.2.5, p. 402. *)
Lemma cubical_cube_charts_disjoint q (e : 'I_q -> X) :
  injective e -> (forall j, cubical_lattice n m (e j)) ->
  forall j i, j != i ->
    cubical_cube_chart (e j) @` W `&`
      cubical_cube_chart (e i) @` @closure YT W = set0.
Proof.
move=> he hl j i hji; rewrite cubical_unit_box_closure.
rewrite (cubical_cube_chart_image (hl j)).
rewrite (cubical_cube_chart_closed_image (hl i)).
apply/seteqP; split=> // x [hxj hxi].
have hxi' : cubical_cell (e i) x.
  rewrite -(cubical_stratum_closed_cell (hl i)); split=> //.
  by exists (e j)=> //; exact: hl.
have := cubical_cell_centre_unique (cubical_lattice_integer (hl j)).1
  (cubical_lattice_integer (hl i)).1 hxj hxi'.
by move/he/eqP; rewrite (negbTE hji).
Qed.

(** Source for [cubical_normal_skeleton_span]: supporting lemma; the normal
    currents in the skeletons are linear combinations of oriented cubes, by the
    third proposition of 4.2.3 (p. 400) applied to the finitely many cubes
    meeting spt T; for m > n the current is 0 by 4.1.10 (p. 364); Federer 4.2.5,
    p. 402. *)
Lemma cubical_normal_skeleton_span T :
  is_normal_current T -> spt m T `<=` cubical_skeleton n m ->
  spt k (bd k T) `<=` cubical_skeleton n k ->
  exists q (z : 'I_q -> X) (r : 'I_q -> R),
    (forall j, cubical_lattice n m (z j)) /\ T = \sum_j r j *: Q (z j).
Proof.
move=> hN hS hB.
have [hmn|hnm] := leqP m n; last first.
  exists 0%N, (fun _ => 0), (fun _ => 0); split=> [[]//|].
  by rewrite big_ord0; exact: current_above_dimension.
have [hFlat hMass] := normal_current_flat_finite_mass hN.
have [q [e [he [hl hcov]]]] := cubical_closed_cells_enumeration m hN.2.
pose L (j : 'I_q) : Y -> X := cubical_cube_chart (e j).
pose hL j := @cubical_cube_chart_affine R n m (e j).
have hInj j : injective (L j) := cubical_cube_chart_injective (hl j).
have hDisj := cubical_cube_charts_disjoint he hl.
have hSupp : spt m T `<=` \bigcup_j L j @` @closure YT W.
  move=> x hx; have [z hz hzx] := cubical_skeleton_closed_cells hmn (hS x hx).
  have [j hj] := hcov z hz (ex_intro _ x (conj hx hzx)).
  exists j=> //; rewrite /L hj cubical_unit_box_closure.
  by rewrite (cubical_cube_chart_closed_image hz).
have hBd : spt k (bd k T) `<=` \bigcup_j L j @` (@closure YT W `\` W).
  move=> x hx; have hxT := current_boundary_support_subset hx.
  have [z hz hzx] := cubical_skeleton_frontier_cells hmn (hB x hx).
  have [j hj] := hcov z hz (ex_intro _ x (conj hxT hzx.1)).
  exists j=> //; rewrite /L hj cubical_unit_box_closure.
  by rewrite (cubical_cube_chart_frontier hz).
have [r hr] := federer_4_2_3_3 hW hWm hL hInj hDisj hFlat hMass hSupp hBd.
by exists q, e, r; split.
Qed.

(** Source for [cubical_skeleton_normal_span_chart]: supporting lemma; the
    normal currents T of Federer 4.2.5, p. 402, with spt T in W'_m and spt
    boundary T in W'_(m-1) are the real linear combinations of the oriented
    cubes L_z#(E^m restricted W) with z in Z^n_m (m = k + 1). *)
Lemma cubical_skeleton_normal_span_chart T :
  [/\ is_normal_current T, spt m T `<=` cubical_skeleton n m &
    spt k (bd k T) `<=` cubical_skeleton n k] <->
  exists q (z : 'I_q -> X) (r : 'I_q -> R),
    (forall j, cubical_lattice n m (z j)) /\ T = \sum_j r j *: Q (z j).
Proof.
split=> [[hN hS hB]|[q [z [r [hz ->]]]]].
  exact: cubical_normal_skeleton_span.
have [hS hB] := cubical_cube_span_support r hz.
split=> //; apply: (@span_ind (@is_normal_current R h2 n _ hFullX m) q r
  (fun j => Q (z j)))=> [|c S T'|j].
- exact: normal_current_zero.
- exact: normal_current_linear.
- exact: (cubical_oriented_cube_normal h2 (hz j)).1.
Qed.

(** Source for [integral_intmul]: supporting lemma; integer multiples of
    integral currents are integral, Federer 4.1.24, p. 381; used for the
    additive group generated by the oriented cubes, 4.2.5, p. 402. *)
Let integral_intmul T (c : int) :
  is_integral_current T -> is_integral_current (c%:~R *: T).
Proof.
move=> hT; have hG := @integral_current_union_subgroup R h2 n m _ hFullX.
rewrite scaler_int.
have hnat p : is_integral_current (T *+ p).
  elim: p=> [|p ih]; first by rewrite mulr0n; exact: subgroup_unit hG.
  by rewrite mulrS; exact: subgroup_mul hG _ _ hT ih.
case: c=> p; first by rewrite -pmulrn; exact: hnat.
by rewrite NegzE mulrNz -pmulrn; exact: subgroup_inv hG _ (hnat p.+1).
Qed.

(** Source for [cubical_skeleton_integral_span_chart]: supporting lemma; the
    integral currents T of Federer 4.2.5, p. 402, with spt T in W'_m and spt
    boundary T in W'_(m-1) are the integer linear combinations of the oriented
    cubes L_z#(E^m restricted W) with z in Z^n_m (m = k + 1); the integers come
    from the postscript of the third proposition of 4.2.3, p. 400. *)
Lemma cubical_skeleton_integral_span_chart T :
  [/\ is_integral_current T, spt m T `<=` cubical_skeleton n m &
    spt k (bd k T) `<=` cubical_skeleton n k] <->
  exists q (z : 'I_q -> X) (r : 'I_q -> int),
    (forall j, cubical_lattice n m (z j)) /\
    T = \sum_j (r j)%:~R *: Q (z j).
Proof.
split=> [[[K hK] hS hB]|[q [z [r [hz ->]]]]].
  have hN := (integral_current_normal_supported hK).1.
  have hRect : is_rectifiable_current T.
    by exists K; exact: integral_current_is_rectifiable_supported hK.
  have [hmn|hnm] := leqP m n; last first.
    exists 0%N, (fun _ => 0), (fun _ => 0); split=> [[]//|].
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
have [hS hB] := cubical_cube_span_support (fun j => (r j)%:~R) hz.
split=> //.
have hG := @integral_current_union_subgroup R h2 n m _ hFullX.
apply: (big_ind (@is_integral_current R h2 n _ hFullX m)).
- exact: subgroup_unit hG.
- by move=> S T' hS' hT'; exact: subgroup_mul hG _ _ hS' hT'.
- move=> j _; apply: integral_intmul.
  exact: (cubical_oriented_cube_integral h2 (hz j)).
Qed.

(** Source for [federer_4_2_5_normal_span]: Federer (1969), 4.2.5, p. 402,
    direct formalisation (normal currents), quoted in ASCII notation: "in case
    m>0, N_m(R^n) n {T: spt T c W'_m, spt dT c W'_(m-1)} is the vectorspace
    generated by the oriented m dimensional cubes [H^m restricted W'(z)] wedge
    e_lambda with z in Z^n_m, lambda in Lambda(n,m) and im lambda = {i: z_i is
    even}"; here m = k + 1. *)
Theorem federer_4_2_5_normal_span T :
  [/\ is_normal_current T, spt m T `<=` cubical_skeleton n m &
    spt k (bd k T) `<=` cubical_skeleton n k] <->
  exists q (z : 'I_q -> X) (lam : 'I_q -> Lambda n m)
    (hz : forall j, cubical_lattice n m (z j))
    (hlam : forall j,
      Lambda_set (lam j) = [set i : 'I_n | cubical_even (z j i)]%SET)
    (r : 'I_q -> R),
    T = \sum_j r j *: cubical_hausdorff_cube h2 (hz j) (hlam j).
Proof.
split.
  move=> /cubical_skeleton_normal_span_chart [q [z [r [hz ->]]]].
  have hex j : exists lam : Lambda n m,
      Lambda_set lam = [set i : 'I_n | cubical_even (z j i)]%SET.
    exact: cubical_lambda_exists (hz j).
  have [lam hlam] := boolp.choice hex.
  exists q, z, lam, hz, hlam, r; apply: eq_bigr=> j _.
  by rewrite (cubical_oriented_cube_hausdorff h2 (hz j) (hlam j)).
move=> [q [z [lam [hz [hlam [r ->]]]]]].
apply/cubical_skeleton_normal_span_chart.
exists q, z, r; split=> //; apply: eq_bigr=> j _.
by rewrite (cubical_oriented_cube_hausdorff h2 (hz j) (hlam j)).
Qed.

(** Source for [federer_4_2_5_integral_span]: Federer (1969), 4.2.5, p. 402,
    direct formalisation (integral currents), quoted in ASCII notation:
    "moreover I_m(R^n) n {T: spt T c W'_m, spt dT c W'_(m-1)} is the additive
    group generated by these oriented cubes", the cubes [H^m restricted W'(z)]
    wedge e_lambda with z in Z^n_m, lambda in Lambda(n,m) and im lambda = {i:
    z_i is even}; here m = k + 1. *)
Theorem federer_4_2_5_integral_span T :
  [/\ is_integral_current T, spt m T `<=` cubical_skeleton n m &
    spt k (bd k T) `<=` cubical_skeleton n k] <->
  exists q (z : 'I_q -> X) (lam : 'I_q -> Lambda n m)
    (hz : forall j, cubical_lattice n m (z j))
    (hlam : forall j,
      Lambda_set (lam j) = [set i : 'I_n | cubical_even (z j i)]%SET)
    (r : 'I_q -> int),
    T = \sum_j (r j)%:~R *: cubical_hausdorff_cube h2 (hz j) (hlam j).
Proof.
split.
  move=> /cubical_skeleton_integral_span_chart [q [z [r [hz ->]]]].
  have hex j : exists lam : Lambda n m,
      Lambda_set lam = [set i : 'I_n | cubical_even (z j i)]%SET.
    exact: cubical_lambda_exists (hz j).
  have [lam hlam] := boolp.choice hex.
  exists q, z, lam, hz, hlam, r; apply: eq_bigr=> j _.
  by rewrite (cubical_oriented_cube_hausdorff h2 (hz j) (hlam j)).
move=> [q [z [lam [hz [hlam [r ->]]]]]].
apply/cubical_skeleton_integral_span_chart.
exists q, z, r; split=> //; apply: eq_bigr=> j _.
by rewrite (cubical_oriented_cube_hausdorff h2 (hz j) (hlam j)).
Qed.

End CubicalSkeletonCurrentSpan.
