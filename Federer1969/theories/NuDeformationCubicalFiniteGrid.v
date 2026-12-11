(** Federer (1969), 4.2.26, p. 431, (4.2.9)^nu. A common compact
    support gives one finite grid of possible cells for the original
    integral cubical terms. The descriptions in 4.2.5 apply on that
    grid, including the point cubes of degree zero. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet CurrentSpaces CurrentBoundary
  CurrentSupportGeometry CurrentBoundarySupport CurrentAboveDimension
  CurrentDirac IntegralCurrentClassesUP IntegralCurrentUnionGroups
  IntegralCurrentUnionInclusions TopologicalGroupUP ZeroRectifiableCompactIndex
  RectifiableZeroPolyhedral EuclideanOpenBoxMeasurability
  FlatBoxRigidityAffine FlatBoxRigidityAffineInteger CubicalSkeletonParity
  CubicalSkeleton CubicalSkeletonTopology CubicalSkeletonStrata
  CubicalRetractionGeometry
  CubicalSkeletonCurrentChart CubicalSkeletonCurrentCover
  CubicalSkeletonCurrentCube CubicalSkeletonCurrentSpan
  CubicalSkeletonCurrentPoint DeformationTheoremCube.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CubicalFiniteGrid.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C d := (@current_space R h2 n Full hFull d).
Local Notation spt d := (@current_support R h2 n Full hFull d).
Local Notation intg d := (@is_integral_current R h2 n Full hFull d).
Local Notation bd j := (@current_boundary R h2 n j Full hFull).

(** Source for [nu_deformation_cubical_basis]: the generators of
    Federer 4.2.5, p. 402. In degree zero use the Dirac current at the
    centre. This is the actual cell basis for 4.2.26, p. 431. *)
Definition nu_deformation_cubical_basis m (z : X) : C m :=
  match m as d return C d with
  | 0%N => @dirac_current R h2 n Full hFull z
  | k.+1 => @cubical_oriented_cube R h2 k n z
  end.

(** Source for [nu_deformation_cubical_boundary_support]: the lower
    skeleton condition of Federer 4.2.9(5), p. 406, as used in the
    variant of 4.2.26, p. 431, is required when the degree is positive. *)
Definition nu_deformation_cubical_boundary_support m (P : C m) : Prop :=
  (match m as d return C d -> Prop with
   | 0%N => fun _ => True
   | k.+1 => fun S => spt k (bd k S) `<=` cubical_skeleton n k
   end) P.

(** Source for [nu_deformation_cubical_basis_integral]: the generators
    in the actual finite grid of 4.2.5 are integral, by 4.2.9(6),
    p. 406, and its degree-zero case, p. 408. *)
Lemma nu_deformation_cubical_basis_integral m (z : X) :
  intg m (@nu_deformation_cubical_basis m z).
Proof.
case: m=> [|k] /=; apply: integral_polyhedral_current_is_integral.
- exact: (@deformation_dirac_integral_polyhedral R h2 n z).
exact: (@deformation_cube_integral_polyhedral R h2 n k z).
Qed.

(** Source for [nu_deformation_cubical_grid_sum_integral]: any signed
    integer combinations of the actual generators remain integral,
    Federer 4.2.5, p. 402, and 4.1.24, p. 381. *)
Lemma nu_deformation_cubical_grid_sum_integral m q
    (z : 'I_q -> X) (c : 'I_q -> int) :
  intg m (\sum_j (c j)%:~R *: @nu_deformation_cubical_basis m (z j)).
Proof.
have hG := @integral_current_union_subgroup R h2 n m Full hFull.
have [hZero hAdd _] := hG.
apply: (big_ind (intg m)).
- exact: hZero.
- move=> P Q hP hQ; exact: (hAdd P Q hP hQ).
move=> j _.
apply: (@deformation_subgroup_intmul R (C m) _ _ (c j) hG).
exact: nu_deformation_cubical_basis_integral.
Qed.

Section FixedGrid.
Variable K : smooth_compact_set hNX Full.
Local Notation A := (smooth_compact_carrier K).
Variable q : nat.
Variable e : 'I_q -> X.
Hypothesis hE : injective e.

(** Source for [nu_deformation_cubical_fixed_points]: apply the
    point representation of Federer 4.1.29, p. 386, on the given
    compact and add integer contributions at equal point cubes,
    as in 4.2.5, p. 402. The grid comes from the common compact. *)
Local Lemma nu_deformation_cubical_fixed_points (P : C 0%N) :
  (forall z, cubical_lattice n 0 z ->
    (exists x, A x /\ cubical_closed_cell z x) -> exists j, e j = z) ->
  intg 0%N P -> spt 0%N P `<=` A -> spt 0%N P `<=` cubical_skeleton n 0 ->
  exists c : 'I_q -> int,
    P = \sum_j (c j)%:~R *: @nu_deformation_cubical_basis 0%N (e j).
Proof.
move=> hCover hP hK hS.
pose KS := @Build_smooth_compact_set R X NX hNX Full (spt 0%N P)
  (fun _ _ => Logic.I) (integral_current_is_normal hP).2.
have hPoly := (rectifiable_zero_polyhedral_union_iff P).1
  (integral_current_is_rectifiable hP).
have [s eP] := @integral_polyhedral_zero_point_sum_in_support_index R h2 n
  Full hFull KS P hPoly (fun _ hx => hx).
pose t := in_tuple s.
pose z (a : 'I_(size s)) : X := proj1_sig (tnth t a).2.
pose r (a : 'I_(size s)) : int := (tnth t a).1.
have hHit a : exists j, e j = z a.
  have hx : spt 0%N P (z a) := proj2_sig (tnth t a).2.
  have hL := (cubical_skeleton0P (z a)).1 (hS (z a) hx).
  apply: (hCover (z a) hL); exists (z a); split.
    exact: hK (z a) hx.
  move=> i; by rewrite (negbTE (cubical_lattice0_odd hL i)).
have [index hIndex] := choice hHit.
pose c j : int := \sum_(a | index a == j) r a.
exists c.
rewrite eP /compact_integer_point_sum big_tnth -/t.
change ((\sum_a (r a)%:~R *: @nu_deformation_cubical_basis 0%N (z a)) =
  \sum_j (c j)%:~R *: @nu_deformation_cubical_basis 0%N (e j)).
rewrite (partition_big index predT) //=.
apply: eq_bigr=> j _.
have eCast : ((c j)%:~R : R) = \sum_(a | index a == j) (r a)%:~R.
  rewrite /c; apply: (big_ind2 (fun (p : int) (a : R) => p%:~R = a)).
  - by rewrite mulr0z.
  - by move=> a b p v ea eb; rewrite intrD ea eb.
  by move=> a _.
rewrite eCast scaler_suml.
apply: eq_bigr=> a /eqP ha.
by rewrite -ha hIndex.
Qed.

(** Source for [nu_deformation_cubical_fixed_positive]: the proof of
    Federer 4.2.5, p. 402, on an already enumerated grid, using the
    integer case of 4.2.3. All terms supported in K use that same grid. *)
Local Lemma nu_deformation_cubical_fixed_positive k (P : C k.+1) :
  (forall j, cubical_lattice n k.+1 (e j)) ->
  (forall z, cubical_lattice n k.+1 z ->
    (exists x, A x /\ cubical_closed_cell z x) -> exists j, e j = z) ->
  intg k.+1 P -> spt k.+1 P `<=` A ->
  spt k.+1 P `<=` cubical_skeleton n k.+1 ->
  nu_deformation_cubical_boundary_support P ->
  exists c : 'I_q -> int,
    P = \sum_j (c j)%:~R *: @nu_deformation_cubical_basis k.+1 (e j).
Proof.
move=> hL hCover hP hK hS hB.
have [hmn|hnm] := leqP k.+1 n; last first.
  exists (fun _ => 0); rewrite big1.
    exact: current_above_dimension.
  by move=> j _; rewrite mulr0z scale0r.
pose L (j : 'I_q) := @cubical_cube_chart R n k.+1 (e j).
pose YT := real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R k.+1)).
pose W := @cubical_unit_box R k.+1.
pose hAffine j := @cubical_cube_chart_affine R n k.+1 (e j).
have hInj j : injective (L j) := cubical_cube_chart_injective (hL j).
have hDisj := cubical_cube_charts_disjoint hE hL.
have hSupp : spt k.+1 P `<=` \bigcup_j L j @` @closure YT W.
  move=> x hx.
  have [z hz hxz] := cubical_skeleton_closed_cells hmn (hS x hx).
  have [j hj] := hCover z hz (ex_intro _ x (conj (hK x hx) hxz)).
  exists j=> //; rewrite /L hj cubical_unit_box_closure.
  by rewrite (cubical_cube_chart_closed_image hz).
have hBd : spt k (bd k P) `<=` \bigcup_j L j @` (@closure YT W `\` W).
  move=> x hx; have hxP := current_boundary_support_subset hx.
  have [z hz hxz] := cubical_skeleton_frontier_cells hmn (hB x hx).
  have [j hj] := hCover z hz (ex_intro _ x (conj (hK x hxP) hxz.1)).
  exists j=> //; rewrite /L hj cubical_unit_box_closure.
  by rewrite (cubical_cube_chart_frontier hz).
have hRect := integral_current_is_rectifiable hP.
have [hFlat hMass] := rectifiable_current_is_flat_finite_mass hRect.
pose hW := @cubical_unit_box_coordinate R k.+1.
pose hWm := open_coordinate_box_measurable hW.
have [c hc] := federer_4_2_3_3_integer_exists hW hWm hAffine hInj hDisj
  hFlat hMass hSupp hBd hRect.
by exists c.
Qed.

(** Source for [nu_deformation_cubical_fixed_grid_span]: the same
    finite grid gives integer coefficients for every term supported
    in the common compact, Federer 4.2.5, p. 402, supplying the limit
    step in 4.2.26, p. 431. *)
Lemma nu_deformation_cubical_fixed_grid_span m (P : C m) :
  (forall j, cubical_lattice n m (e j)) ->
  (forall z, cubical_lattice n m z ->
    (exists x, A x /\ cubical_closed_cell z x) -> exists j, e j = z) ->
  intg m P -> spt m P `<=` A -> spt m P `<=` cubical_skeleton n m ->
  nu_deformation_cubical_boundary_support P ->
  exists c : 'I_q -> int,
    P = \sum_j (c j)%:~R *: @nu_deformation_cubical_basis m (e j).
Proof.
case: m P=> [|k] P hL hCover hP hK hS hB.
- exact: nu_deformation_cubical_fixed_points hCover hP hK hS.
exact: nu_deformation_cubical_fixed_positive hL hCover hP hK hS hB.
Qed.
End FixedGrid.
End CubicalFiniteGrid.
