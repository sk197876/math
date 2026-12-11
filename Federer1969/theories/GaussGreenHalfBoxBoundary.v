(** Federer (1969), 4.1.31, p. 391:
    within the original open cube,
    the boundary of the positive
    half-box is minus the coordinate
    middle-face current. The proof identifies
    the actual characteristic current with
    the old Cartesian product before
    invoking its exact boundary law. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom TensorUP Bilinear RealNormUP NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanCartesianMap EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext CurrentSpaces CurrentBoundary CurrentDirac
  CurrentDomainTransport CurrentCartesianDomain CurrentCartesianProductSealed
  CurrentCartesianEuclideanCharacteristic ScalarOrientedSegmentInterval
  OpenEuclideanCharacteristicCurrent CurrentOpenConstantDensity MeasureUP MeasureBasic
  OpenEuclideanCharacteristicLocalEquality GaussGreenHalfBoxUP GaussGreenHalfBoxGeometry
  GaussGreenHalfBoxProductGeometry GaussGreenHalfBoxProductBoundary.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section HalfBoxBoundary.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable j : nat.
Local Notation U := (@gauss_green_unit_cube R 1%N).
Local Notation B := (@gauss_green_unit_cube R j).
Local Notation W := (@gauss_green_unit_cube R j.+1).
Local Notation P := (@gauss_green_positive_half_box R j).
Local Notation hU := (@gauss_green_unit_cube_interior R 1%N).
Local Notation hB := (@gauss_green_unit_cube_interior R j).
Local Notation hW := (@gauss_green_unit_cube_interior R j.+1).
Local Notation AB := (@euclidean_cartesian_set R 1%N j U B).
Local Notation hAB := (@current_cartesian_domain_open R 1%N j U B hU hB).
Local Notation eDomain := (@gauss_green_unit_cube_product R j).
Local Notation transport := (fun k=>@current_domain_transport R h2 (1+j)%N
  AB hAB W eDomain hW k).
Local Notation I := ([set z : R_n R 1%N | 0<z ord0<1]).
Local Notation hI := (@scalar_segment_interval_measurable R 0 1).
Local Notation hBMeas := (@euclidean_distribution_measure_open R j B
  (@gauss_green_unit_cube_open R j)).
Local Notation hPMeas := (@euclidean_distribution_measure_open R j.+1 P
  (@gauss_green_half_boxes_open R j).1).
Local Notation T := (@euclidean_fundamental_current_open R h2 j B hB).
Local Notation S := (@open_euclidean_characteristic_current R h2 1%N U hU I hI).
Local Notation Product := (fun i k=>@CartesianCurrentProduct.value R h2 1%N j i k U B hU hB).

(** Source for [gauss_green_half_box_current_product]: the
    characteristic current of W+ on
    W is the actual ordered
    interval product with the transverse
    Euclidean current, as invoked in
    4.1.31, p. 391, by 4.1.8,
    p. 362. Only equal original
    domain presentations are transported. *)
Theorem gauss_green_half_box_current_product :
  transport j.+1 (Product 1%N j S T)=
    @open_euclidean_characteristic_current R h2 j.+1 W hW P hPMeas.
Proof.
have eSet : @euclidean_cartesian_set R 1%N j I B= P.
  exact: esym (@gauss_green_positive_half_box_product R j).
have hProductMeas : measure_measurable (@euclidean_lebesgue_measure R j.+1)
    (@euclidean_cartesian_set R 1%N j I B).
  rewrite eSet; exact hPMeas.
have hTail : @open_euclidean_characteristic_current R h2 j B hB B hBMeas=T.
  apply: open_euclidean_characteristic_whole_on_domain.
  by move=> x hx.
have hProduct := @current_cartesian_euclidean_characteristic R h2 1%N j U B hU hB
  I B hI hBMeas hProductMeas.
rewrite hTail in hProduct; rewrite hProduct.
rewrite current_domain_transport_open_characteristic.
exact: (@open_euclidean_characteristic_set_equal R h2 j.+1 W hW
  (@euclidean_cartesian_set R 1%N j I B) P hProductMeas hPMeas eSet).
Qed.

(** Source for [gauss_green_half_box_boundary]: the
    exact negative sign in the
    displayed half-box boundary of 4.1.31,
    p. 391. The actual middle
    face is the point product
    delta_0 times E^j from 4.1.8,
    p. 362. The later Hausdorff
    action adapter retains its literal
    coordinate orientation. *)
Theorem gauss_green_half_box_boundary :
  @current_boundary R h2 j.+1 j W hW
    (@open_euclidean_characteristic_current R h2 j.+1 W hW P hPMeas)=
    -transport j (Product 0%N j (@dirac_current R h2 1%N U hU 0) T).
Proof.
have hBoundary := @gauss_green_half_product_boundary R h2 j B hB.
have hTransport := congr1 (transport j) hBoundary.
rewrite current_domain_transport_boundary gauss_green_half_box_current_product
  -scaleN1r (linZ (hom_linear (transport j))) scaleN1r in hTransport.
exact: hTransport.
Qed.
End HalfBoxBoundary.
