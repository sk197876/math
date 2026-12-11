(** Federer (1969), 4.1.31, p.391:
    the original constant middle-face vector
    orients the exact coordinate face
    of W. First orient its
    associated linear plane, then restrict
    to W and transport through
    equality of the original point
    sets. All actual face points
    and the literal vector are retained. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals topology.
From Federer Require Import ModuleQuotient SubspaceCarrier RealNormUP
  NormMetric InnerNorm HilbertFormCompactness GrassmannSubspaces
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading ExteriorNorm
  AssociatedSubspace NonzeroSimple CurrentCoefficientNorms
  EuclideanSubmanifoldUP LinearPlaneSubmanifold SubmanifoldOpenRestriction
  SubmanifoldOrientationUP SubmanifoldConstantPlaneOrientation
  SubmanifoldOrientationOpenRestriction SubmanifoldOrientationSetTransport
  GaussGreenHalfBoxUP GaussGreenHalfBoxGeometry
  GaussGreenMiddleFaceGeometry GaussGreenMiddleFaceAlgebra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MiddleFaceOrientation.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable j:nat.
Local Notation X:=(R_n R j.+1).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R j.+1)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation v:=(@gauss_green_middle_face_vector R j).
Local Notation Plane:=[set x:X|FedererSimple.T v x].
Local Notation W:=(@gauss_green_unit_cube R j.+1).
Local Notation Face:=(@gauss_green_middle_face R j).
Local Notation VT:=(real_norm_metric_space (@current_vector_mass_real_norm R h2 j.+1 j)).

(** Source for [gauss_green_middle_face_plane_patch]: Federer 4.1.31, p. 391.
    Intersecting the coordinate hyperplane with the open box gives its middle face. *)
Local Lemma gauss_green_middle_face_plane_patch:Plane `&` W=Face.
Proof.
rewrite (@gauss_green_middle_face_vector_associated_plane R h2 j).
apply/seteqP;split=>x [hx hy];by split.
Qed.

(** Source for [gauss_green_middle_face_submanifold]:
    the actual middle face is
    a class-one j-submanifold, 4.1.31,
    p.391. Identity coordinates on
    its associated j-plane and restriction
    to the original open W
    suffice; j=0 is included. *)
Theorem gauss_green_middle_face_submanifold:
  @is_euclidean_submanifold R j.+1 j 1 Face.
Proof.
have hSimple:=@gauss_green_middle_face_vector_simple R j.
have hUnit:=@gauss_green_middle_face_vector_unit R h2 j.
have hNonzero:v!=0.
  by rewrite -(exterior_norm_eq0 h2 (@euclidean_inner_productP R j.+1))
    hUnit oner_eq0.
pose z:=nonzero_simple_lift hNonzero hSimple.
pose Z:=@associated_G R X j h2 z.
have hPlane:@is_euclidean_submanifold R j.+1 j 1 Plane.
  exact:(@linear_plane_submanifold R j.+1 j 1 Z).
have hPatch:=@euclidean_submanifold_open_restriction R j.+1 j 1
  Plane W hPlane (@gauss_green_unit_cube_open R j.+1).
by rewrite gauss_green_middle_face_plane_patch in hPatch.
Qed.

(** Source for [gauss_green_middle_face_constant_orientation]:
    the exact v=e_2 wedge ...
    wedge e_n is a continuous
    unit orienting field on the
    original face, 4.1.31, p.391.
    Only actual open restriction and
    equal-set field transport are used;
    no ambient extension is selected. *)
Theorem gauss_green_middle_face_constant_orientation:
  @is_submanifold_orienting_field R h2 j.+1 j Face
    (fun _ : set_type (Face:set XT)=>(v:VT)).
Proof.
have hPlane:=@simple_plane_constant_orienting_field R h2 j.+1 j v
  (@gauss_green_middle_face_vector_simple R j)
  (@gauss_green_middle_face_vector_unit R h2 j).
have hPatch:=@submanifold_orientation_restriction_laws R h2 j.+1 j
  Plane W (fun _ : set_type (Plane:set XT)=>(v:VT))
  (@gauss_green_unit_cube_open R j.+1) hPlane.
apply:(@submanifold_orienting_field_set_transport R h2 j.+1 j
  (Plane `&` W) Face
  (@submanifold_orientation_restriction R h2 j.+1 j Plane W
    (fun _ : set_type (Plane:set XT)=>(v:VT)))
  (fun _ : set_type (Face:set XT)=>(v:VT))
  gauss_green_middle_face_plane_patch _ hPatch).
by move=>a b hSame.
Qed.
End MiddleFaceOrientation.
