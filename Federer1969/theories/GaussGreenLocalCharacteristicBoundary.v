(** Federer (1969), 4.1.31, p. 391:
    after the inside side is
    identified, the original characteristic current
    and the actual half-box current
    coincide on W. Their boundaries
    therefore have the same literal
    negative Hausdorff face action there.
    The side hypotheses in this
    adapter are the intermediate alternatives
    proved from nonzero boundary support. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading CurrentSpaces CurrentBoundary CurrentOpenRestriction
  CurrentOpenRestrictionBoundary CurrentOpenDensityActionUP
  EuclideanCharacteristicCurrent OpenEuclideanCharacteristicCurrent
  EuclideanDistributionMeasureContext EuclideanLebesgueDimensions
  OpenEuclideanCharacteristicLocalEquality MeasureUP MeasureRestriction HausdorffMeasure
  GaussGreenHalfBoxUP GaussGreenHalfBoxGeometry GaussGreenMiddleFaceGeometry
  GaussGreenHalfBoxHausdorffBoundary GaussGreenNegativeHalfBoxHausdorffBoundary
  GaussGreenHalfBoxBoundarySupport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section LocalCharacteristicBoundary.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable j : nat.
Local Notation X := (R_n R j.+1).
Local Notation NX := (inner_norm (@euclidean_inner_productP R j.+1)).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R j.+1))).
Local Notation W := (@gauss_green_unit_cube R j.+1).
Local Notation P := (@gauss_green_positive_half_box R j).
Local Notation N := (@gauss_green_negative_half_box R j).
Local Notation Face := (@gauss_green_middle_face R j).
Local Notation hW := (@gauss_green_unit_cube_interior R j.+1).
Local Notation Full := (fun _ : X=>True).
Local Notation hFull := (fun (x : X) (_ : True)=>norm_full_domain_interior NX x).
Local Notation H := (@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R j.+1)) j).
Variables A B : set X.
Hypothesis hOpen : @open XT A.
Hypothesis hBoundary : B=(@closure XT A `\` A).
Hypothesis hPlane : B `&` W=Face.
Local Notation hA := (@euclidean_distribution_measure_open R j.+1 A hOpen).

(** Source for [gauss_green_inside_positive_carrier]: the
    original A and W+ agree
    on W when W+ lies
    inside and W- outside, 4.1.31,
    p. 391. The actual open-set
    boundary excludes points of the
    middle face from A. *)
Theorem gauss_green_inside_positive_carrier :
  P `<=` A -> N `<=` (~` A) -> forall x,W x->(A x<->P x).
Proof.
move=> hPositive hNegative x hWx; split; last exact: hPositive x.
move=> hAx.
have hNotFace : ~Face x.
  move=> hFx.
  have hBx : B x by have h := hFx; rewrite -hPlane in h; exact h.1.
  rewrite hBoundary in hBx; exact: hBx.2 hAx.
have hSide : (P `|` N) x by rewrite -gauss_green_half_boxes_cover; split.
case: hSide=> hPx; first exact hPx.
exact: False_ind _ ((@hNegative x hPx) hAx).
Qed.

(** Source for [gauss_green_local_positive_boundary_action]:
    the first equality of the
    original local computation in 4.1.31,
    p. 391, identifies the boundary
    of E^n restricted A with
    the negative literal Hausdorff face
    current on W. No mass,
    normality or Hausdorff finiteness is
    assumed for this identity. *)
Theorem gauss_green_local_positive_boundary_action :
  P `<=` A -> N `<=` (~` A) ->
  @is_open_current_density_action R h2 j.+1 j W hW
    (measure_restrict H Face) (fun _=> -@gauss_green_middle_face_vector R j)
    (@current_open_restriction R h2 j.+1 j W Full hW hFull (fun _ _=>Logic.I)
      (@current_boundary R h2 j.+1 j Full hFull
        (@euclidean_characteristic_current R h2 j.+1 A hA))).
Proof.
move=> hPositive hNegative.
have hLocal := @open_euclidean_characteristic_local_equal R h2 j.+1 W hW
  A P hA (@euclidean_distribution_measure_open R j.+1 P
    (@gauss_green_half_boxes_open R j).1)
  (gauss_green_inside_positive_carrier hPositive hNegative).
rewrite current_open_restriction_boundary.
change (@is_open_current_density_action R h2 j.+1 j W hW
  (measure_restrict H Face) (fun _=> -@gauss_green_middle_face_vector R j)
  (@current_boundary R h2 j.+1 j W hW
    (@open_euclidean_characteristic_current R h2 j.+1 W hW A hA))).
rewrite hLocal; exact: gauss_green_half_box_hausdorff_boundary.
Qed.

(** Source for [gauss_green_inside_negative_carrier]: the
    reverse original side choice identifies
    A with W- on W,
    4.1.31, p. 391. *)
Theorem gauss_green_inside_negative_carrier :
  N `<=` A -> P `<=` (~` A) -> forall x,W x->(A x<->N x).
Proof.
move=> hNegative hPositive x hWx; split; last exact: hNegative x.
move=> hAx.
have hNotFace : ~Face x.
  move=> hFx.
  have hBx : B x by have h := hFx; rewrite -hPlane in h; exact h.1.
  rewrite hBoundary in hBx; exact: hBx.2 hAx.
have hSide : (P `|` N) x by rewrite -gauss_green_half_boxes_cover; split.
case: hSide=> hNx; last exact hNx.
exact: False_ind _ ((@hPositive x hNx) hAx).
Qed.

(** Source for [gauss_green_local_negative_boundary_action]:
    the other original side gives
    the positive literal Hausdorff face
    action in 4.1.31, p. 391. *)
Theorem gauss_green_local_negative_boundary_action :
  N `<=` A -> P `<=` (~` A) ->
  @is_open_current_density_action R h2 j.+1 j W hW
    (measure_restrict H Face) (fun _=>@gauss_green_middle_face_vector R j)
    (@current_open_restriction R h2 j.+1 j W Full hW hFull (fun _ _=>Logic.I)
      (@current_boundary R h2 j.+1 j Full hFull
        (@euclidean_characteristic_current R h2 j.+1 A hA))).
Proof.
move=> hNegative hPositive.
have hLocal := @open_euclidean_characteristic_local_equal R h2 j.+1 W hW
  A N hA (@euclidean_distribution_measure_open R j.+1 N
    (@gauss_green_half_boxes_open R j).2)
  (gauss_green_inside_negative_carrier hNegative hPositive).
rewrite current_open_restriction_boundary.
change (@is_open_current_density_action R h2 j.+1 j W hW
  (measure_restrict H Face) (fun _=>@gauss_green_middle_face_vector R j)
  (@current_boundary R h2 j.+1 j W hW
    (@open_euclidean_characteristic_current R h2 j.+1 W hW A hA))).
rewrite hLocal; exact: gauss_green_negative_half_box_hausdorff_boundary.
Qed.

(** Source for [gauss_green_local_boundary_unit_sign]:
    the original boundary-support argument and
    both half-box computations yield an
    actual sign +1 or -1,
    4.1.31, p. 391. The inside
    side is derived, not supplied.
    There is no additional mass,
    normality or Hausdorff finiteness premise. *)
Theorem gauss_green_local_boundary_unit_sign :
  @current_support R h2 j.+1 Full hFull j
    (@current_boundary R h2 j.+1 j Full hFull
      (@euclidean_characteristic_current R h2 j.+1 A hA)) 0 ->
  exists c : R,(c= 1 \/ c= -1) /\
    @is_open_current_density_action R h2 j.+1 j W hW
      (measure_restrict H Face) (fun _=>c*:@gauss_green_middle_face_vector R j)
      (@current_open_restriction R h2 j.+1 j W Full hW hFull (fun _ _=>Logic.I)
        (@current_boundary R h2 j.+1 j Full hFull
          (@euclidean_characteristic_current R h2 j.+1 A hA))).
Proof.
move=> hSupport.
have hSides := @gauss_green_half_box_sides_from_boundary_support R h2 j A hOpen
  B hBoundary hPlane hSupport.
case: hSides=> [[hPositive hNegative]|[hNegative hPositive]].
- exists (-1); split; first by right.
  have hAction := gauss_green_local_positive_boundary_action hPositive hNegative.
  have hField : (fun _ : X=>(-1:R)*:@gauss_green_middle_face_vector R j)=
      (fun _=> -@gauss_green_middle_face_vector R j).
    by apply: funext=> x; rewrite scaleN1r.
  by rewrite hField.
- exists 1; split; first by left.
  have hAction := gauss_green_local_negative_boundary_action hNegative hPositive.
  have hField : (fun _ : X=>(1:R)*:@gauss_green_middle_face_vector R j)=
      (fun _=>@gauss_green_middle_face_vector R j).
    by apply: funext=> x; rewrite scale1r.
  by rewrite hField.
Qed.
End LocalCharacteristicBoundary.
