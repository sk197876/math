(** Federer (1969), 4.1.31, p.391:
    collect the original middle-face
    orientation, topology and finite measure
    properties for the literal coefficient
    comparison. Every set and vector
    is the already specified original
    cube face or ordered coordinate
    exterior product. No current representation
    or geometric hypothesis is introduced. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient SubspaceCarrier RealNormUP
  NormMetric InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading ExteriorNorm AssociatedSubspace
  CurrentCoefficientNorms EuclideanSubmanifoldUP SubmanifoldOrientationUP
  HausdorffMeasure GaussGreenHalfBoxUP GaussGreenMiddleFaceGeometry
  GaussGreenMiddleFaceAlgebra GaussGreenMiddleFaceOrientation
  GaussGreenMiddleFaceTopology GaussGreenMiddleFaceMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MiddleFaceProperties.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable j:nat.
Local Notation X:=(R_n R j.+1).
Local Notation XT:=(real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R j.+1))).
Local Notation v:=(@gauss_green_middle_face_vector R j).
Local Notation Face:=(@gauss_green_middle_face R j).
Local Notation EN:=(@exterior_norm R h2 X (@euclidean_inner_product R j.+1)
  (@euclidean_inner_productP R j.+1) j).
Local Notation VT:=(real_norm_metric_space (@current_vector_mass_real_norm R h2 j.+1 j)).
Local Notation H:=(@hausdorff_measure R XT j).

(** Source for [gauss_green_middle_face_properties]:
    the full local face package
    used after straightening in 4.1.31,
    p.391. The literal constant
    vector orients every face point,
    the face is connected and
    contains the original origin, and
    its exact Hausdorff measure is
    positive and finite. The j=0
    empty-product and singleton endpoint is
    retained without an orientability claim
    outside the printed positive-degree convention. *)
Theorem gauss_green_middle_face_properties:
  simple v /\ EN v= 1 /\
  [set x:X|FedererSimple.T v x]=[set x:X|x ord0=0] /\
  @is_euclidean_submanifold R j.+1 j 1 Face /\
  @connected XT Face /\ Face 0 /\
  @is_submanifold_orienting_field R h2 j.+1 j Face
    (fun _ : set_type (Face:set XT)=>(v:VT)) /\
  H Face=((2:R)^+j)%:E /\ (0<H Face< +oo)%E.
Proof.
split;first exact:(@gauss_green_middle_face_vector_simple R j).
split;first exact:(@gauss_green_middle_face_vector_unit R h2 j).
split;first exact:(@gauss_green_middle_face_vector_associated_plane R h2 j).
split;first exact:(@gauss_green_middle_face_submanifold R h2 j).
split;first exact:(@gauss_green_middle_face_connected R j).
split;first exact:(@gauss_green_middle_face_contains_origin R j).
split;first exact:(@gauss_green_middle_face_constant_orientation R h2 j).
split;first exact:(@gauss_green_middle_face_hausdorff_volume R j).
exact:(@gauss_green_middle_face_hausdorff_positive_finite R j).
Qed.
End MiddleFaceProperties.
