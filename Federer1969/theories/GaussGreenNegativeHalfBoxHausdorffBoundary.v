(** Federer (1969), 4.1.31, p. 391:
    choosing W- as the inside
    half-box reverses the original middle
    face sign. The two characteristic
    currents sum to the Euclidean
    current, whose boundary is zero
    on the original open cube. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormDifferentialUP InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading
  CurrentSpaces CurrentBoundary CurrentOpenDensityActionUP CurrentOpenDensityActionScale
  OpenEuclideanCharacteristicCurrent EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  MeasureUP MeasureRestriction HausdorffMeasure GaussGreenHalfBoxUP GaussGreenHalfBoxGeometry
  GaussGreenMiddleFaceGeometry GaussGreenHalfBoxComplement GaussGreenHalfBoxHausdorffBoundary.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [gauss_green_negative_half_box_hausdorff_boundary]:
    the opposite signed Hausdorff face
    current for the other original
    side in 4.1.31, p. 391.
    The first-coordinate orientation remains fixed
    while the inside side changes. *)
Theorem gauss_green_negative_half_box_hausdorff_boundary
    (R : realType) (h2 : (1+1:R)!=0) j :
  @is_open_current_density_action R h2 j.+1 j
    (@gauss_green_unit_cube R j.+1) (@gauss_green_unit_cube_interior R j.+1)
    (measure_restrict (@hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R j.+1)) j)
      (@gauss_green_middle_face R j))
    (fun _=>@gauss_green_middle_face_vector R j)
    (@current_boundary R h2 j.+1 j (@gauss_green_unit_cube R j.+1)
      (@gauss_green_unit_cube_interior R j.+1)
      (@open_euclidean_characteristic_current R h2 j.+1
        (@gauss_green_unit_cube R j.+1) (@gauss_green_unit_cube_interior R j.+1)
        (@gauss_green_negative_half_box R j)
        (@euclidean_distribution_measure_open R j.+1 (@gauss_green_negative_half_box R j)
          (@gauss_green_half_boxes_open R j).2))).
Proof.
have hPositive := @gauss_green_half_box_hausdorff_boundary R h2 j.
have hNegative := @open_current_density_scale_action R h2 j.+1 j
  (@gauss_green_unit_cube R j.+1) (@gauss_green_unit_cube_interior R j.+1)
  (measure_restrict (@hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R j.+1)) j)
    (@gauss_green_middle_face R j))
  (measure_restrict_is_measure (@hausdorff_measure_is_measure R
    (inner_metric_space (@euclidean_inner_productP R j.+1)) j)
    (@gauss_green_middle_face R j))
  (fun _=> -@gauss_green_middle_face_vector R j) _ (-1) hPositive.
have hField : (fun _ : R_n R j.+1=>(-1:R)*: -@gauss_green_middle_face_vector R j)=
    (fun _=>@gauss_green_middle_face_vector R j).
  by apply: funext=> x; rewrite scaleN1r opprK.
rewrite hField scaleN1r in hNegative.
rewrite gauss_green_negative_half_boundary; exact: hNegative.
Qed.
