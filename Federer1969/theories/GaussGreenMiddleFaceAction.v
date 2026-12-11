(** Federer (1969), 4.1.31, p. 391:
    the actual middle-face point product
    acts by Hausdorff measure with
    the literal ordered orientation e_2
    wedge ... wedge e_n. Reuse
    the original point slice, actual
    differential of the coordinate inclusion,
    and the earlier isometric integral
    transport, without a new representation
    premise. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom TensorUP Bilinear RealNormUP NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanBlockCoordinates EuclideanBlockLinearMaps
  EuclideanCartesianMap EuclideanLebesgueDimensions EuclideanHausdorffLebesgue
  ExteriorGrading FiniteExteriorPowers ExteriorMaps AlternatingForms AlternatingDual
  AlternatingPairing CurrentSpaces CurrentEvaluation CurrentOpenDensityActionUP
  CurrentDirac CurrentCartesianDomain CurrentCartesianSliceSealed
  CurrentCartesianProductSealed CurrentCartesianProductAction CurrentCartesianPointSlice
  CurrentCartesianPointInclusion CurrentOpenConstantDensity
  SmoothFunctionSpaceUP SmoothTestSpaces SmoothTestEvaluation
  SmoothFormPullbackUP SmoothFormPullbackSealed
  MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureSubsetIntegral
  MeasureRestriction RestrictedIntegralIdentity HausdorffMeasure HausdorffSimilarityRestriction
  SummableRealFunctionUP PartialFunctionUP PartialFunctionPrecomposition PartialZeroExtension
  EuclideanDistributionMeasureContext GaussGreenHalfBoxUP GaussGreenHalfBoxGeometry
  GaussGreenMiddleFaceGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section MiddleFaceAction.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable j : nat.
Local Notation Y := (R_n R j).
Local Notation X := (R_n R j.+1).
Local Notation A := (@gauss_green_unit_cube R 1%N).
Local Notation B := (@gauss_green_unit_cube R j).
Local Notation hA := (@gauss_green_unit_cube_interior R 1%N).
Local Notation hB := (@gauss_green_unit_cube_interior R j).
Local Notation AB := (@euclidean_cartesian_set R 1%N j A B).
Local Notation hAB := (@current_cartesian_domain_open R 1%N j A B hA hB).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R j)).
Local Notation YI := (inner_metric_space (@euclidean_inner_productP R j)).
Local Notation XI := (inner_metric_space (@euclidean_inner_productP R j.+1)).
Local Notation Leb := (@euclidean_lebesgue_measure R j).
Local Notation H := (@hausdorff_measure R XI j).
Local Notation Face := (@gauss_green_middle_face R j).
Local Notation v := (@gauss_green_middle_face_vector R j).
Local Notation top := (e_lambda (@coordinate_basis R j) (ord_tuple j)).
Local Notation delta := (@dirac_current R h2 1%N A hA 0).
Local Notation E := (@euclidean_fundamental_current_open R h2 j B hB).
Local Notation C := (@CartesianCurrentProduct.value R h2 1%N j 0%N j A B hA hB delta E).
Local Notation Slice := (@CartesianSlice.value R h2 1%N j 0%N j A B hA hB delta).
Local Notation f := (@current_cartesian_point_inclusion R 1%N j 0).
Local Notation Q := (@euclidean_last_injection_map R 1%N j).
Local Notation EB := (@current_smooth_space R h2 j B hB j).
Local Notation EC := (@current_smooth_space R h2 j.+1 AB hAB j).
Local Notation vb := (@current_smooth_value R h2 j B hB j).
Local Notation vc := (@current_smooth_value R h2 j.+1 AB hAB j).
Local Notation hEC := (@current_smooth_space_laws R h2 j.+1 AB hAB j).
Local Notation IC := (smooth_test_inclusion hEC).

(** Source for [gauss_green_middle_face_product_action]:
    delta_0 times E^j is precisely
    Hausdorff measure on the original
    middle face with e_2 wedge
    ... wedge e_n orientation, 4.1.31,
    p. 391, by the point-product
    calculation of 4.1.8, p. 362.
    The actual integral is retained
    on every original compact test. *)
Theorem gauss_green_middle_face_product_action :
  @is_open_current_density_action R h2 j.+1 j AB hAB
    (measure_restrict H Face) (fun _=>v) C.
Proof.
move=> phi.
have hOrigin : A 0 := (@gauss_green_cube_origin R 0%N).1.
pose Image := (fun y hy=>@current_cartesian_point_inclusion_image
  R 1%N j A B 0 hOrigin y hy).
pose hSmooth := @current_cartesian_point_inclusion_smooth R 1%N j B hB 0.
pose pull := @SmoothFormPullback.operator R h2 j j.+1 j B AB hB hAB f Image hSmooth.
pose F x := pairing v (@current_test_value R h2 j.+1 AB hAB j phi x).
have hPair y (hy : B y) :
    pairing top (@current_test_value R h2 j B hB j (Slice phi) y)=F (f y).
  have hSlice := @current_cartesian_point_slice R h2 1%N j j
    A B hA hB 0 hOrigin phi y hy.
  have hPull := @smooth_form_pullback_values R j j.+1 j B AB EC EB vc vb f pull
    (@SmoothFormPullback.laws R h2 j j.+1 j B AB hB hAB f Image hSmooth)
    (IC phi) y Q hy
    (@current_cartesian_point_inclusion_differential R 1%N j B hB 0 y hy).
  rewrite hSlice hPull A_m_dual_pairing gauss_green_middle_face_exterior_inclusion.
  reflexivity.
have hSource := @current_open_constant_density_action R h2 j j B hB top (Slice phi).
change (is_measure_subset_integral Leb B
  (real_total_integrand (fun y=>pairing top
    (@current_test_value R h2 j B hB j (Slice phi) y)))
  (@current_value R h2 j B hB j E (Slice phi))%:E) in hSource.
rewrite -(@current_cartesian_product_action R h2 1%N j 0%N j A B hA hB delta E phi)
  in hSource.
have hPulled : is_measure_subset_integral Leb B
    (partial_function_precompose f (real_total_integrand F))
    (@current_value R h2 j.+1 AB hAB j C phi)%:E.
  apply: (measure_integral_graph_equivalent _ hSource)=> y z.
  case: (pselect (B y))=> hy.
  - rewrite !partial_function_zero_extension_on //.
    change (partial_function_graph (real_total_integrand
      (fun t=>pairing top (@current_test_value R h2 j B hB j (Slice phi) t))) y z <->
      partial_function_graph (real_total_integrand F) (f y) z).
    by rewrite !real_total_integrand_graph hPair.
  - by rewrite !partial_function_zero_extension_off.
have hBMeas : measure_measurable Leb B.
  exact: (@euclidean_distribution_measure_open R j B (@gauss_green_unit_cube_open R j)).
have hRestricted := (@restricted_integral_zero_extension_iff R Y Leb
  (euclidean_lebesgue_is_measure R j) B
  (partial_function_precompose f (real_total_integrand F))
  (@current_value R h2 j.+1 AB hAB j C phi)%:E hBMeas).2 hPulled.
have hLeb : @hausdorff_measure R YI j=Leb.
  apply: funext=> Z; exact: (@euclidean_hausdorff_spherical_lebesgue R j Z).1.
rewrite -hLeb in hRestricted.
have hSameMap : f=@euclidean_last_injection R 1%N j by reflexivity.
have [hLeft hDistance] := @gauss_green_middle_face_isometry R j.
have hImage := @hausdorff_similarity_subset_integral R YI XI
  (@euclidean_last_injection R 1%N j) (@euclidean_last_block_map R 1%N j)
  1 (@ltr01 R) hLeft (fun x y=>eq_trans (hDistance x y) (esym (mul1r _)))
  j B (real_total_integrand F) (@current_value R h2 j.+1 AB hAB j C phi)%:E.
rewrite hSameMap in hRestricted.
have hIntegral := hImage hRestricted.
rewrite expr1n mul1e gauss_green_middle_face_image in hIntegral.
exact: hIntegral.
Qed.
End MiddleFaceAction.
