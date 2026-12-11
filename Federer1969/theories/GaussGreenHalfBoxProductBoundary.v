(** Federer (1969), 4.1.31, p. 391:
    the exact negative middle-face term
    follows from the first scalar
    interval boundary and the original
    product boundary in 4.1.8, p. 360.
    The zero-dimensional transverse factor uses
    its separate printed boundary case. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom TensorUP Bilinear RealNormUP NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanCartesianMap EuclideanLebesgueDimensions
  CurrentSpaces CurrentBoundary CurrentDirac CurrentDegreeTransportIdentity
  CurrentCartesianDomain CurrentCartesianProductSealed CurrentCartesianProductBilinear
  CurrentCartesianBoundaryPositive CurrentCartesianBoundaryFirstZero
  OpenEuclideanCharacteristicCurrent CurrentOpenConstantDensity
  OpenEuclideanFundamentalBoundary ScalarOrientedSegmentInterval
  GaussGreenHalfBoxUP GaussGreenHalfBoxGeometry
  GaussGreenScalarHalfIntervalBoundary MeasureUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section HalfBoxProductBoundary.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Local Notation X := (R_n R 1%N).
Local Notation U := (@gauss_green_unit_cube R 1%N).
Local Notation hU := (@gauss_green_unit_cube_interior R 1%N).
Local Notation I := ([set z : X | 0<z ord0<1]).
Local Notation hI := (@scalar_segment_interval_measurable R 0 1).
Local Notation S := (@open_euclidean_characteristic_current R h2 1%N U hU I hI).
Local Notation delta := (@dirac_current R h2 1%N U hU 0).

(** Source for [gauss_green_half_product_boundary]:
    boundary(E^1 restricted (0,1) times E^j)
    equals minus delta_0 times E^j
    within (-1,1) times the original
    transverse open domain. This is
    the product computation invoked by
    4.1.31, p. 391. It covers
    n=1 without a boundary of
    a degree-zero current. *)
Theorem gauss_green_half_product_boundary j
    (B : set (R_n R j))
    (hB : forall y,B y->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R j)) B y) :
  @current_boundary R h2 (1+j)%N j
    (@euclidean_cartesian_set R 1%N j U B)
    (@current_cartesian_domain_open R 1%N j U B hU hB)
    (@CartesianCurrentProduct.value R h2 1%N j 1%N j U B hU hB S
      (@euclidean_fundamental_current_open R h2 j B hB))=
    -@CartesianCurrentProduct.value R h2 1%N j 0%N j U B hU hB delta
      (@euclidean_fundamental_current_open R h2 j B hB).
Proof.
case: j B hB=> [|j] B hB.
- have hBoundary := @current_cartesian_boundary_first_zero R h2 1%N 0%N
    U B hU hB 0%N S (@euclidean_fundamental_current_open R h2 0%N B hB).
  rewrite current_degree_transport_identity gauss_green_positive_scalar_boundary in hBoundary.
  rewrite -scaleN1r (bilZl (@current_cartesian_product_bilinear R h2
    1%N 0%N 0%N 0%N U B hU hB)) scaleN1r in hBoundary.
  exact: hBoundary.
- have hBoundary := @current_cartesian_boundary_positive R h2 1%N j.+1
    U B hU hB 0%N j S (@euclidean_fundamental_current_open R h2 j.+1 B hB).
  rewrite !current_degree_transport_identity gauss_green_positive_scalar_boundary
    euclidean_fundamental_current_open_boundary_zero
    (bil0r (@current_cartesian_product_bilinear R h2 1%N j.+1 1%N j U B hU hB))
    scaler0 addr0 in hBoundary.
  rewrite -scaleN1r (bilZl (@current_cartesian_product_bilinear R h2
    1%N j.+1 0%N j.+1 U B hU hB)) scaleN1r in hBoundary.
  exact: hBoundary.
Qed.
End HalfBoxProductBoundary.
