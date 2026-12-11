(** Federer (1969), 4.1.31, p.390:
    all original assertions for the opaque
    planar current. The independent action,
    zero boundary, literal support and failure
    of local flatness concern one actual
    current, without an extra representation premise. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ModuleQuotient FiniteCoordinates GrassmannSubspaces AssociatedSubspace
  FieldFirstCoordinatePlane GrassmannSimpleUnitRepresentative NormConvexConnected
  FiniteNormSubspaceClosed SubmanifoldOrientationUP SubmanifoldConstantPlaneOrientation
  SubmanifoldOrientationCurrentUP SubmanifoldOrientationCurrentSealed
  RelativelyClosedSubmanifoldSubsetFinite SubmanifoldOrientationCurrentLocallyFlat
  CurrentCoefficientNorms CurrentSpaces CurrentBoundary FlatCurrentsUP
  CurrentSupportLinearUnion CurrentGermLocalGroup FlatCurrentUnion FlatCurrentScalarClosure
  LocallyFlatPointCriterion PlanarNonflatCoordinates
  PlanarNonflatGeometry PlanarNonflatCurrentUP PlanarNonflatCurrentSealed
  PlanarNonflatCurrentBoundary PlanarNonflatCurrentSupport PlanarNonflatCurrentNotFlat.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section PlanarNonflatCurrentLaws.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Local Notation U := (fun _ : R_n R 2%N => True).
Local Notation hU := (@planar_nonflat_domain_open R).
Local Notation T := (@PlanarNonflatCurrent.value R h2).

(** Source for [planar_nonflat_current_value_action]: the
    opaque actual value satisfies the literal
    derivative-integral and signed endpoint formula.
    See Federer 4.1.31, p. 390. *)
Theorem planar_nonflat_current_value_action :
  @is_planar_nonflat_current R h2 T.
Proof. exact: (@PlanarNonflatCurrent.laws R h2). Qed.

(** Source for [planar_nonflat_current_value_boundary]: the
    actual opaque current has zero boundary.
    See Federer 4.1.31, p. 390. *)
Theorem planar_nonflat_current_value_boundary :
  @current_boundary R h2 2%N 0%N U hU T=0.
Proof. exact: (@planar_nonflat_current_boundary_zero R h2 T planar_nonflat_current_value_action). Qed.

(** Source for [planar_nonflat_current_value_support]: the
    actual opaque current has exactly the
    printed unit horizontal segment as support.
    See Federer 4.1.31, p. 390. *)
Theorem planar_nonflat_current_value_support :
  @current_support R h2 2%N U hU 1%N T=@planar_nonflat_unit_segment R.
Proof. exact: (@planar_nonflat_current_support R h2 T planar_nonflat_current_value_action). Qed.

(** Source for [planar_nonflat_current_value_axis_support]:
    the original current is supported on
    the printed horizontal manifold B={x:x2=0}.
    See Federer 4.1.31, p. 390. *)
Theorem planar_nonflat_current_value_axis_support :
  @current_support R h2 2%N U hU 1%N T `<=` @planar_nonflat_axis R.
Proof.
move=> x hx; exact: (@planar_nonflat_current_support_upper R h2 T
  planar_nonflat_current_value_action x hx).2.
Qed.

(** Source for [planar_nonflat_current_value_compact]: its
    exact original support is compact.
    See Federer 4.1.31, p. 390. *)
Theorem planar_nonflat_current_value_compact :
  @compact (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R 2%N)))
    (@current_support R h2 2%N U hU 1%N T).
Proof. exact: (@planar_nonflat_current_compact R h2 T planar_nonflat_current_value_action). Qed.

(** Source for [planar_nonflat_current_value_nonzero]: the
    actual printed example is nonzero.
    See Federer 4.1.31, p. 390. *)
Theorem planar_nonflat_current_value_nonzero : T<>0.
Proof. exact: (@planar_nonflat_current_nonzero R h2 T planar_nonflat_current_value_action). Qed.

(** Source for [planar_nonflat_current_value_not_flat]: the
    actual opaque current is not flat.
    See Federer 4.1.31, p. 390. *)
Theorem planar_nonflat_current_value_not_flat :
  ~@is_flat_current R h2 2%N 1%N U hU T.
Proof. exact: (@planar_nonflat_current_not_flat R h2 T planar_nonflat_current_value_action). Qed.

(** Source for [planar_nonflat_current_value_not_locally_flat]:
    this current proves the original failure
    when local flatness is omitted from
    the orientability support theorem in p.390.
    See Federer 4.1.31, p. 390. *)
Theorem planar_nonflat_current_value_not_locally_flat :
  ~@is_locally_flat_current R h2 2%N 1%N U hU T.
Proof. exact: (@planar_nonflat_current_not_locally_flat R h2 T planar_nonflat_current_value_action). Qed.
Local Notation X := (R_n R 2%N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R 2%N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R 2%N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation C := (@current_space R h2 2%N U hU 1%N).
Local Notation support := (@current_support R h2 2%N U hU 1%N).
Local Notation B := (@planar_nonflat_axis R).
Local Notation origin := (@planar_nonflat_axis_point R 0).
Local Notation component := (@connected_component XT B origin).

(** Source for [planar_nonflat_axis_geometry]: the horizontal line B
    in the example of Federer 4.1.31, p. 390, is a closed connected
    orientable one-dimensional submanifold of the plane. *)
Theorem planar_nonflat_axis_geometry :
  @closed XT B /\ @connected XT B /\
  @is_orientable_euclidean_submanifold R h2 2%N 1%N B.
Proof.
have [Z hZ] := @field_first_coordinate_plane R 1%N 1%N.
have hAxis : B = (grassmann_val Z : set X).
  apply: funext=> x; apply: propext; split.
  - move=> hx; apply: (hZ x).2; exact: (@planar_nonflat_last_block_zero R x).2 hx.
  - move=> hx; apply: (@planar_nonflat_last_block_zero R x).1; exact: (hZ x).1 hx.
split.
- rewrite hAxis; exact: (@finite_norm_subspace_closed R X NX hNX 2%N
    (@coordinate_basis R 2%N) (@coordinate_basisP R 2%N)
    (grassmann_val Z) 1%N (grassmann_proof Z)).
split.
- rewrite hAxis; apply: (@norm_inner_convex_connected R X NX hNX).
  move=> x y hx hy c _ _; exact: subspace_add (subspace_scale _ hx) (subspace_scale _ hy).
- have [v [hs [hu hp]]] := @grassmann_simple_unit_representative R h2 X
    (@euclidean_inner_product R 2%N) (@euclidean_inner_productP R 2%N) 1%N Z.
  have hPlane : B = [set x : X | FedererSimple.T v x].
    rewrite hAxis; apply: funext=> x; apply: propext; split.
    + exact: (hp x).2.
    + exact: (hp x).1.
  rewrite hPlane; exact: (@simple_plane_orientable R h2 2%N 1%N v (ltn0Sn 0) hs hu).
Qed.

(** Source for [planar_nonflat_component_hypotheses]: Federer 4.1.31(2),
    pp. 389–390. The horizontal axis is the component through the origin.
    It meets the support of the current. The extraneous support is
    relatively closed and the boundary support misses the manifold. *)
Theorem planar_nonflat_component_hypotheses :
  component = B /\ @closed (subspace_topology.subspace (U : set XT)) (support T `\` B) /\
  (@current_support R h2 2%N U hU 0%N (@current_boundary R h2 2%N 0%N U hU T)
    `<=` U `\` B) /\ (exists x, component x /\ support T x) /\
  ~ (component `<=` support T).
Proof.
have hOrigin : B origin := @planar_nonflat_axis_second_coordinate R 0.
have hComponent : component = B := @connected_component_id XT B origin hOrigin
  planar_nonflat_axis_geometry.2.1.
have hExtra : support T `\` B = set0.
  apply/seteqP; split; last by move=> x [].
  move=> x [hx hn]; exact: hn (@planar_nonflat_current_value_axis_support x hx).
have hFirst : support T origin.
  rewrite planar_nonflat_current_value_support; split; last exact: hOrigin.
  by rewrite planar_nonflat_axis_first_coordinate lexx ler01.
split; first exact: hComponent.
split; first by rewrite hExtra; exact: closed0.
split.
- rewrite planar_nonflat_current_value_boundary; move=> x hx.
  exact: False_ind _ (@current_zero_has_empty_support R h2 2%N 0%N U hU x hx).
split.
- exists origin; split; last exact hFirst.
  by rewrite hComponent.
- move=> hAll.
have hFar : component (@planar_nonflat_axis_point R 2).
  rewrite hComponent; exact: (@planar_nonflat_axis_second_coordinate R 2).
have hMember := @hAll _ hFar.
rewrite planar_nonflat_current_value_support in hMember.
have hUpper := (andP hMember.1).2.
rewrite planar_nonflat_axis_first_coordinate in hUpper.
have hBad : (2%:R:R) <= 1%:R := hUpper.
by rewrite ler_nat in hBad.
Qed.

(** Source for [planar_nonflat_no_flat_germ_comparison]: the planar
    example after Federer 4.1.31(2), p. 390. Agreement near the whole
    horizontal axis with a locally flat current would make the printed
    current locally flat, by the point criterion of 4.1.12, p. 368. *)
Theorem planar_nonflat_no_flat_germ_comparison (S : C) :
  @is_locally_flat_current R h2 2%N 1%N U hU S ->
  ~ (support (T - S) `<=` U `\` B).
Proof.
move=> hS hAgreement; apply: planar_nonflat_current_value_not_locally_flat.
apply: (@locally_flat_point_criterion R h2 2%N 1%N U hU T).2 => x hx.
case: (pselect (B x))=> hAxis.
- have [Q [hQ hNear]] := (@locally_flat_point_criterion R h2 2%N 1%N U hU S).1 hS x hx.
  exists Q; split; first exact: hQ.
  have hUnion := @current_support_linear_union R h2 2%N 1%N U hU 1 (T-S) (S-Q).
  rewrite scale1r addrA subrK in hUnion.
  move=> hAt; have [hDiff|hOther] := @hUnion x hAt.
  + exact: (@hAgreement x hDiff).2 hAxis.
  + exact: hNear hOther.
- exists 0; split; first exact: (@flat_current_zero R h2 2%N 1%N U hU).
  rewrite subr0; move=> hAt; exact: hAxis (@planar_nonflat_current_value_axis_support x hAt).
Qed.

(** Source for [planar_nonflat_orientation_comparison_fails]: the
    support conclusion of Federer 4.1.31(2), p. 389, fails for the
    current printed on p. 390. For each orientation of its actual
    component, the oriented Hausdorff current exists on the whole
    plane. No real multiple has the claimed support agreement. *)
Theorem planar_nonflat_orientation_comparison_fails
    (zeta : set_type (B : set XT) -> real_norm_metric_space
      (@current_vector_mass_real_norm R h2 2%N 1%N)) :
  @is_submanifold_orienting_field R h2 2%N 1%N B zeta ->
  exists P : C, @is_submanifold_orientation_current R h2 2%N 1%N U hU B zeta P /\
    forall r : R, ~ (support (T - r*:P) `<=` U `\` B).
Proof.
move=> hZeta.
have [hClosed [_ [_ [hManifold _]]]] := planar_nonflat_axis_geometry.
have hRelative : @closed (subspace_topology.subspace (U : set XT)) B.
  apply/closed_subspaceP; exists B; [exact hClosed|reflexivity].
have hFinite := @relatively_closed_submanifold_subset_compact_finite R 2%N 1%N B B U
  hManifold (fun _ hx => hx) hRelative.
pose hBU := fun (x : X) (_ : B x) => Logic.I.
pose P := @SubmanifoldOrientationCurrent.value R h2 2%N 1%N U hU B zeta
  hBU hManifold hFinite hZeta.
have hP := @SubmanifoldOrientationCurrent.laws R h2 2%N 1%N U hU B zeta
  hBU hManifold hFinite hZeta.
have hLoc := @submanifold_orientation_current_locally_flat R h2 2%N 1%N U hU
  B zeta P hBU hManifold hFinite hZeta hP.
have hLocZero : @is_locally_flat_current R h2 2%N 1%N U hU 0.
  move=> gamma; exact: (@flat_current_scalar_multiplier R h2 2%N 1%N U hU gamma 0
    (@flat_current_zero R h2 2%N 1%N U hU)).
exists P; split; first exact hP.
move=> r; apply: planar_nonflat_no_flat_germ_comparison.
have hScaled := @locally_flat_current_linear_combination R h2 2%N 1%N U hU r P 0 hLoc hLocZero.
by rewrite addr0 in hScaled.
Qed.
End PlanarNonflatCurrentLaws.
