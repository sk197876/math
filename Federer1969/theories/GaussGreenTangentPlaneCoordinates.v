(** Federer (1969), 4.5.6, pp. 478–479. The associated plane of the
    unit tangent vector is a coordinate hyperplane in an orthogonal
    frame. The sign of its transverse vector may be chosen separately. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom ModuleQuotient TensorUP GrassmannAbbreviations
  EuclideanInnerProduct
  InnerNorm InnerMetric FiniteCoordinates CoordinateProjection Bilinear
  BilinearNegation
  OrthogonalMaps OrthogonalFinite OrthogonalGroupTopology
  OrthogonalGroupHaarMeasure
  SimpleUnitTransitivity
  ExteriorGrading ExteriorPowers ExteriorMaps ExteriorMapScaling ExteriorNorm
  FiniteExteriorPowers
  AssociatedSubspace AssociatedSubspaceIsomorphism SimpleElementary
  SimpleZeroDegree
  SliceRectifiableKernelAlgebra GaussGreenMiddleFaceGeometry
  GaussGreenMiddleFaceAlgebra
  GaussGreenExteriorNormal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenTangentPlaneCoordinates.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable j : nat.
Local Notation n := (j.+1).
Local Notation X := (R_n R n).
Local Notation hInner := (@euclidean_inner_productP R n).
Local Notation ip := (@euclidean_inner_product R n).
Local Notation L := ({linear X -> X}).
Local Notation v0 := (@gauss_green_middle_face_vector R j).
Local Notation e0 := (@coordinate_basis R n ord0).
Local Notation unit v := (exterior_norm h2 hInner v = 1).
Local Notation plane v := ([set x : X | FedererSimple.T v x]).

(** Source for [gauss_green_tangent_frame]: the tangent orientation
    can be expressed in an orthogonal coordinate frame in the
    halfspace argument of 4.5.6, pp. 478–479. The signed empty product
    is included for ambient dimension one. *)
Lemma gauss_green_tangent_frame (v : exterior_power X j) :
  (simple v \/ j = 0%N) -> unit v ->
  exists (q : L) (c : R),
    [ /\ is_orthogonal_map ip ip q, c = 1 \/ c = -1 &
      v = c *: exterior_power_map q j v0 ].
Proof.
case: j v => [|k] v hv hUnit.
- pose Y := R_n R 1.
  pose w := @gauss_green_middle_face_vector R 0%N.
  have [c [t e]] := @slice_rectifiable_scaled_product R Y 0%N v hv.
  rewrite (tuple0 t) empty_e_lambda in e.
  have e0V : w = exterior_zeroth_inclusion Y 1.
    exact: (simple_zero_iff _).1 (@gauss_green_middle_face_vector_simple R 0%N).
  have eV : v = c *: w by rewrite e e0V.
  have hc : `|c| = 1.
    move: hUnit; by rewrite eV exterior_norm_scale
      (@gauss_green_middle_face_vector_unit R h2 0%N) mulr1.
  exists (linear_id Y), c; constructor.
  - by move=> x y.
  - case: (lerP 0 c)=> hc0; [left|right].
    + by rewrite -[1]hc ger0_norm.
    by rewrite -[1]hc ltr0_norm // opprK.
  by rewrite exterior_power_map_identity.
have [hSimple|hImpossible] := hv; last done.
have [q hq] := @simple_unit_transitive R h2 k.+2 k.+1
  (@gauss_green_middle_face_vector R k.+1) v (ltn0Sn k)
  (@gauss_green_middle_face_vector_simple R k.+1) hSimple
  (@gauss_green_middle_face_vector_unit R h2 k.+1) hUnit.
pose O := @orthogonal_element_map R (R_n R k.+2) (@euclidean_inner_product R
  k.+2)
  (@euclidean_inner_productP R k.+2) k.+2 _ (@coordinate_basisP R k.+2) q.
exists (hom_as_linear O), 1; constructor; [exact:
  orthogonal_element_orthogonal|by left|].
by rewrite scale1r hq.
Qed.

(** Source for [gauss_green_tangent_frame_plane]: the associated
    plane in the proof of 4.5.6 is exactly the image of the
    coordinate kernel under the chosen orthogonal frame. *)
Lemma gauss_green_tangent_frame_plane (q g : L) (c : R) :
  cancel q g -> cancel g q -> c != 0 ->
  plane (c *: exterior_power_map q j v0) = [set x : X | (g x) ord0 = 0].
Proof.
move=> hg hq hc.
apply: funext=> x; apply: propext.
apply: (iff_trans (associated_scale_nonzero _ hc _)).
apply: (iff_trans (@associated_subspace_isomorphism R X X q g j v0 hg hq x)).
change (plane v0 (g x) <-> (g x) ord0 = 0).
by rewrite gauss_green_middle_face_vector_associated_plane.
Qed.

(** Source for [gauss_green_tangent_frame_normal]: in the rotated
    coordinates of 4.5.6, the signed transverse unit vector gives
    the actual strict positive and negative halfspaces. *)
Lemma gauss_green_tangent_frame_normal (q g : L) :
  is_orthogonal_map ip ip q -> cancel g q ->
  inner_norm hInner (q e0) = 1 /\ forall x : X, ip x (q e0) = (g x) ord0.
Proof.
move=> hQ hg; split.
- rewrite (orthogonal_map_norm hInner hInner hQ).
  apply: inner_norm_value; first exact: ler01.
  by rewrite euclidean_inner_basis /coordinate_basis ffunE eqxx expr1n.
move=> x; rewrite -[x in LHS](hg x) hQ.
exact: euclidean_inner_basis.
Qed.
End GaussGreenTangentPlaneCoordinates.
