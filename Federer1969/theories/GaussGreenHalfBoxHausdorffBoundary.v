(** Federer (1969), 4.1.31, p. 391:
    the literal half-box boundary is
    minus Hausdorff measure on B
    intersect W with orientation e_2
    wedge ... wedge e_n. The
    product and integral identifications are
    proved on the actual current
    and original open cube. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import EuclideanCartesianMap
  Hom TensorUP Bilinear RealNormUP NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading CurrentSpaces CurrentBoundary CurrentDirac CurrentDomainTransport
  CurrentDomainTransportDensityAction CurrentOpenDensityActionUP CurrentOpenDensityActionScale
  CurrentCartesianDomain CurrentCartesianProductSealed CurrentOpenConstantDensity
  OpenEuclideanCharacteristicCurrent EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  MeasureUP MeasureRestriction HausdorffMeasure GaussGreenHalfBoxUP GaussGreenHalfBoxGeometry
  GaussGreenHalfBoxProductGeometry GaussGreenMiddleFaceGeometry GaussGreenMiddleFaceAction
  GaussGreenHalfBoxBoundary.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section HalfBoxHausdorffBoundary.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable j : nat.
Local Notation W := (@gauss_green_unit_cube R j.+1).
Local Notation P := (@gauss_green_positive_half_box R j).
Local Notation Face := (@gauss_green_middle_face R j).
Local Notation v := (@gauss_green_middle_face_vector R j).
Local Notation hW := (@gauss_green_unit_cube_interior R j.+1).
Local Notation hP := (@euclidean_distribution_measure_open R j.+1 P
  (@gauss_green_half_boxes_open R j).1).
Local Notation U := (@gauss_green_unit_cube R 1%N).
Local Notation B := (@gauss_green_unit_cube R j).
Local Notation hU := (@gauss_green_unit_cube_interior R 1%N).
Local Notation hB := (@gauss_green_unit_cube_interior R j).
Local Notation AB := (@euclidean_cartesian_set R 1%N j U B).
Local Notation hAB := (@current_cartesian_domain_open R 1%N j U B hU hB).
Local Notation C := (@CartesianCurrentProduct.value R h2 1%N j 0%N j U B hU hB
  (@dirac_current R h2 1%N U hU 0)
  (@euclidean_fundamental_current_open R h2 j B hB)).
Local Notation H := (@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R j.+1)) j).
Local Notation Q := (@current_domain_transport R h2 j.+1 AB hAB W
  (@gauss_green_unit_cube_product R j) hW j C).

(** Source for [gauss_green_half_box_hausdorff_boundary]:
    the exact displayed negative Hausdorff
    face current in 4.1.31,
    p. 391. The signed action
    includes n=1, when the transverse
    orientation is the degree-zero exterior
    unit and its Hausdorff measure
    is counting measure. *)
Theorem gauss_green_half_box_hausdorff_boundary :
  @is_open_current_density_action R h2 j.+1 j W hW
    (measure_restrict H Face) (fun _=> -v)
    (@current_boundary R h2 j.+1 j W hW
      (@open_euclidean_characteristic_current R h2 j.+1 W hW P hP)).
Proof.
have hFace := @current_domain_transport_density_action R h2 j.+1 j
  AB W hAB hW (@gauss_green_unit_cube_product R j)
  (measure_restrict H Face) (fun _=>v) C
  (@gauss_green_middle_face_product_action R h2 j).
have hNegative := @open_current_density_scale_action R h2 j.+1 j W hW
  (measure_restrict H Face)
  (measure_restrict_is_measure (@hausdorff_measure_is_measure R
    (inner_metric_space (@euclidean_inner_productP R j.+1)) j) Face)
  (fun _=>v) Q (-1) hFace.
have hField : (fun _ : R_n R j.+1=>(-1:R)*:v)=(fun _=> -v).
  by apply: funext=> x; rewrite scaleN1r.
rewrite hField scaleN1r in hNegative.
by rewrite gauss_green_half_box_boundary.
Qed.
End HalfBoxHausdorffBoundary.
