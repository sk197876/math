(** Federer (1969), 4.1.31, p. 391:
    the actual boundary-current support
    excludes A on both sides
    of the flattened middle face.
    If both half-boxes lay in
    A, W minus A would
    be Lebesgue null, so the
    boundary would vanish on W. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentBoundary CurrentSupportGeometry
  EuclideanCharacteristicCurrent EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext EuclideanCoordinateHyperplaneNull
  MeasureUP MeasureAlmostBasic EuclideanCharacteristicBoundaryNullComplement
  GaussGreenHalfBoxUP GaussGreenHalfBoxGeometry GaussGreenHalfBoxSides.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HalfBoxBoundarySupport.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable j : nat.
Local Notation X := (R_n R j.+1).
Local Notation NX := (inner_norm (@euclidean_inner_productP R j.+1)).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R j.+1))).
Local Notation Full := (fun _ : X=>True).
Local Notation hFull := (fun (x : X) (_ : True)=>norm_full_domain_interior NX x).
Local Notation W := (@gauss_green_unit_cube R j.+1).
Local Notation Positive := (@gauss_green_positive_half_box R j).
Local Notation Negative := (@gauss_green_negative_half_box R j).
Local Notation Face := (@gauss_green_middle_face R j).
Variable A : set X.
Hypothesis hOpen : @open XT A.
Let hA := @euclidean_distribution_measure_open R j.+1 A hOpen.
Local Notation T := (@euclidean_characteristic_current R h2 j.+1 A hA).
Local Notation Boundary := (@current_boundary R h2 j.+1 j Full hFull T).

(** Source for [gauss_green_not_both_half_boxes]: the
    original argument ruling out both
    W+ and W- inside A,
    4.1.31, p. 391.
    Only the original actual boundary
    support at the flattened point
    is used, not a mass
    or normality premise. *)
Theorem gauss_green_not_both_half_boxes :
  @current_support R h2 j.+1 Full hFull j Boundary 0 ->
  ~(Positive `<=` A /\ Negative `<=` A).
Proof.
move=> hSupport [hPositive hNegative].
have hNull : @euclidean_lebesgue_measure R j.+1 (W `\` A)=0%E.
  apply: (measure_null_subset (euclidean_lebesgue_is_measure R j.+1) _
    (@euclidean_coordinate_hyperplane_null R j.+1 ord0 0)).
  move=> x [hWX hNotA].
  apply: contrapT=> hNotZero.
  have hNotFace : ~Face x by move=> hFace; exact: hNotZero hFace.2.
  have hSide : Positive x \/ Negative x.
    change ((Positive `|` Negative) x); rewrite -gauss_green_half_boxes_cover; by split.
  case: hSide=> hSide.
  - exact: hNotA (@hPositive x hSide).
  - exact: hNotA (@hNegative x hSide).
have hOutside := @euclidean_characteristic_boundary_null_complement R h2 j A W hA
  (@gauss_green_unit_cube_open R j.+1) hNull.
exact: (@hOutside 0 hSupport) (gauss_green_cube_origin R j).1.
Qed.

(** Source for [gauss_green_half_box_sides_from_boundary_support]:
    the actual alternatives W+ inside
    A and W- outside, or
    the reversed alternative, in
    4.1.31, p. 391.
    Openness gives measurability internally.
    Both the existence of an
    inside side and exclusion of
    two inside sides are proved. *)
Theorem gauss_green_half_box_sides_from_boundary_support (B : set X) :
  B=(@closure XT A `\` A) -> B `&` W=Face ->
  @current_support R h2 j.+1 Full hFull j Boundary 0 ->
  (Positive `<=` A /\ Negative `<=` (~` A)) \/
  (Negative `<=` A /\ Positive `<=` (~` A)).
Proof.
move=> hBoundary hPlane hSupport.
apply: (@gauss_green_opposite_half_boxes R j A B hOpen hBoundary hPlane).
exact: gauss_green_not_both_half_boxes hSupport.
Qed.
End HalfBoxBoundarySupport.
