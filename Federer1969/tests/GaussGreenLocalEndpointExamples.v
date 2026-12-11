(** Actual-space endpoints for Federer (1969),
    4.1.31, p. 391: the actual
    one-dimensional half-interval has opposite nonzero
    endpoint signs on its two
    sides, and its upper endpoint
    lies outside the original containing
    interval. The actual opaque cube
    straightening also retains its point
    boundary case. These local checks
    do not assert the global
    connected-boundary theorem in dimension one. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom Bilinear RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanOneCoordinate ExteriorGrading AlternatingForms AlternatingPairing
  CurrentSpaces CurrentBoundary CurrentDirac CurrentPointEvaluation DiracCurrentBounds
  OpenEuclideanCharacteristicCurrent OpenEuclideanCharacteristicLocalEquality
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext ScalarOrientedSegmentInterval
  MeasureUP MeasureIntegralUP MeasureRestriction HausdorffMeasure SummableRealFunctionUP
  SubmanifoldBasicLaws ZeroSubmanifold EuclideanSubmanifoldUP
  NormDiffeomorphismUP GaussGreenHalfBoxUP GaussGreenHalfBoxGeometry
  GaussGreenMiddleFaceGeometry GaussGreenScalarHalfIntervalBoundary
  GaussGreenHalfBoxComplement GaussGreenHalfBoxHausdorffBoundary
  GaussGreenNegativeHalfBoxHausdorffBoundary GaussGreenBoundaryStraighteningUP
  GaussGreenBoundaryStraighteningSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section LocalEndpointExamples.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Local Notation X := (R_n R 1%N).
Local Notation W := (@gauss_green_unit_cube R 1%N).
Local Notation hW := (@gauss_green_unit_cube_interior R 1%N).
Local Notation P := (@gauss_green_positive_half_box R 0%N).
Local Notation N := (@gauss_green_negative_half_box R 0%N).
Local Notation hP := (@euclidean_distribution_measure_open R 1%N P
  (@gauss_green_half_boxes_open R 0%N).1).
Local Notation hN := (@euclidean_distribution_measure_open R 1%N N
  (@gauss_green_half_boxes_open R 0%N).2).
Local Notation CP := (@open_euclidean_characteristic_current R h2 1%N W hW P hP).
Local Notation CN := (@open_euclidean_characteristic_current R h2 1%N W hW N hN).
Local Notation d := (@current_boundary R h2 1%N 0%N W hW).
Local Notation value := (@current_value R h2 1%N W hW 0%N).
Local Notation H := (@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R 1%N)) 0%N).
Local Notation Face := (@gauss_green_middle_face R 0%N).
Local Notation v := (@gauss_green_middle_face_vector R 0%N).

(** Source for [local_positive_interval_boundary]: identify
    the actual positive half-box with
    its original ordered scalar interval,
    supporting the degree-zero transverse endpoint
    of 4.1.31, p. 391. *)
Local Lemma local_positive_interval_boundary : d CP= -@dirac_current R h2 1%N W hW 0.
Proof.
pose I := [set z : X | 0<z ord0<1].
have hCurrent := @open_euclidean_characteristic_local_equal R h2 1%N W hW
  P I hP (@scalar_segment_interval_measurable R 0 1).
have hEqual : forall x,W x->(P x<->I x).
  move=> x hWx; split.
  - move=> [_ hPositive]; apply/andP; split; first exact hPositive.
    have h := hWx ord0; rewrite ltr_norml in h; exact: (andP h).2.
  - move/andP=> [hPositive hUpper]; split; first exact hWx.
    exact hPositive.
rewrite (hCurrent hEqual); exact: gauss_green_positive_scalar_boundary.
Qed.

(** Source for [gauss_green_positive_interval_negative_test]:
    the actual first half-interval has
    boundary value -1 on an
    original unit point test, and
    the final Hausdorff face law
    has exactly that same signed
    integral. This checks 4.1.31,
    p. 391, with n=1. *)
Example gauss_green_positive_interval_negative_test :
  exists phi : @current_test_space R h2 1%N W hW 0%N,
    value (d CP) phi= -1 /\
    is_measure_integral (measure_restrict H Face)
      (real_total_integrand (fun x=>pairing (-v)
        (@current_test_value R h2 1%N W hW 0%N phi x))) (-1:R)%:E.
Proof.
have hOrigin : W 0 := (@gauss_green_cube_origin R 0%N).1.
have [phi hUnit] := @dirac_current_unit_test R h2 1%N W hW 0 hOrigin.
have hValue : value (d CP) phi= -1.
  by rewrite local_positive_interval_boundary current_value_negate hUnit.
exists phi; split; first exact hValue.
have hIntegral := (@gauss_green_half_box_hausdorff_boundary R h2 0%N) phi.
by rewrite hValue in hIntegral.
Qed.

(** Source for [gauss_green_negative_interval_positive_test]:
    the opposite original half-interval has
    value +1 on the same
    type of actual point test,
    and the final Hausdorff action
    retains that sign, 4.1.31,
    p. 391. *)
Example gauss_green_negative_interval_positive_test :
  exists phi : @current_test_space R h2 1%N W hW 0%N,
    value (d CN) phi= 1 /\
    is_measure_integral (measure_restrict H Face)
      (real_total_integrand (fun x=>pairing v
        (@current_test_value R h2 1%N W hW 0%N phi x))) (1:R)%:E.
Proof.
have hOrigin : W 0 := (@gauss_green_cube_origin R 0%N).1.
have [phi hUnit] := @dirac_current_unit_test R h2 1%N W hW 0 hOrigin.
have hBoundary : d CN=@dirac_current R h2 1%N W hW 0.
  by rewrite gauss_green_negative_half_boundary local_positive_interval_boundary opprK.
have hValue : value (d CN) phi= 1 by rewrite hBoundary.
exists phi; split; first exact hValue.
have hIntegral := (@gauss_green_negative_half_box_hausdorff_boundary R h2 0%N) phi.
by rewrite hValue in hIntegral.
Qed.

(** Source for [gauss_green_original_interval_endpoint_exclusion]:
    the endpoint 1 is absent
    from (-1,1), while the actual
    point current at zero is
    nonzero. This guards the original
    local boundary sign of 4.1.31,
    p. 391, against retaining an
    exterior endpoint term. *)
Example gauss_green_original_interval_endpoint_exclusion :
  @dirac_current R h2 1%N W hW (@euclidean_one_embed R 1)=0 /\
    @dirac_current R h2 1%N W hW 0<>0.
Proof.
split.
- apply: dirac_current_outside=> hInside.
  have h := hInside ord0.
  by rewrite /euclidean_one_embed ffunE normr1 ltxx in h.
- have hOrigin : W 0 := (@gauss_green_cube_origin R 0%N).1.
  have [phi hUnit] := @dirac_current_unit_test R h2 1%N W hW 0 hOrigin.
  move=> hZero.
  have hBad : (1:R)=0 by rewrite -hUnit hZero (lin0 (hom_linear value)) hom_zeroE.
  by have := @oner_neq0 R; rewrite hBad eqxx.
Qed.

(** Source for [point_boundary_submanifold]: the
    original point is a class-one
    zero-dimensional submanifold, by 3.1.19,
    p. 231, supporting the smallest
    actual cube-flattening endpoint of 4.1.31,
    p. 391. *)
Local Lemma point_boundary_submanifold :
  @is_euclidean_submanifold R 1%N 0%N 1%N [set x : X | x=0].
Proof.
apply: isolated_points_zero_submanifold=> b hb.
split; first exact hb.
exists 1; split; first exact: ltr01.
move=> u _ hPoint.
change (b+u=0) in hPoint.
change (b=0) in hb.
by rewrite hb in hPoint *.
Qed.

(** Source for [gauss_green_opaque_point_straightening]: the
    actual opaque global coordinate change
    preserves its centre and complete
    point-face equivalence in the smallest
    ambient dimension, checking the final
    independently specified cube laws of
    4.1.31, p. 391. *)
Example gauss_green_opaque_point_straightening :
  let B := [set x : X | x=0] in
  let F := @GaussGreenBoundaryStraightening.forward R 0%N B 0
    point_boundary_submanifold (erefl 0) in
  let g := @GaussGreenBoundaryStraightening.inverse R 0%N B 0
    point_boundary_submanifold (erefl 0) in
  F 0=0 /\ forall y,W y->(g y=0<->y ord0=0).
Proof.
cbn zeta.
have hMaps := @GaussGreenBoundaryStraightening.laws R 0%N
  [set x : X | x=0] 0 point_boundary_submanifold (erefl 0).
split; first exact: gauss_green_straightening_centre hMaps.
move=> y hy; have hFace := gauss_green_straightening_face hMaps (y:=y) hy.
split.
- move=> hZero; exact: (hFace.1 hZero).2.
- move=> hZero; apply: hFace.2; by split.
Qed.
End LocalEndpointExamples.
