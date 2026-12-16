(** Menne (2012), proof of 5.7(7), p. 30.
    The tilt uses the operator norm of the difference
    of the two projections. Passing the good-ball
    estimate to the tangent planes gives the lower
    comparison of the two measures on the good set. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates Hom HomInner HomSpaceTopology EuclideanHomOperator
  EuclideanRectangularAdjoint AdjointUP InnerMetric InnerNorm
  RealNormUP RealSeminormDifference NormMetricScaleContinuity
  MetricSubsetBackground RealMetricBackground CompactSupportFunctionUP
  MeasureDensity SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardHomInnerProduct
  AllardRectifiableVarifolds.
From Menne2012 Require Import ApproximationBadSet DefectProjectionJacobian
  DefectGoodSetTilt DefectGoodJacobianBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DefectGoodRegionJacobian.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R n).
Local Notation F := (R_n R m).
Local Notation H := (Hom E E).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation basis := (@coordinate_basisP R n).
Local Notation Q := (hom_inner_productP P P basis).
Local Notation X := (inner_metric_space P).
Local Notation Y := (inner_metric_space Q).
Local Notation G := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation op := (@euclidean_operator_norm R n n).
Variable p : Hom E F.
Local Notation T := (hom_comp (euclidean_rectangular_adjoint p) p).

Definition menne_defect_plane_tilt (S : G) : R := op ((set_val S : H) - T).

Lemma menne_defect_plane_tilt_test :
  @compactly_supported_continuous_functions R G menne_defect_plane_tilt.
Proof.
split.
- apply: (@metric_fixed_lipschitz_continuous R G (real_line_metric R)
    menne_defect_plane_tilt 1 (@ler01 R))=> S U.
  rewrite real_line_metric_distanceE mul1r /menne_defect_plane_tilt.
  apply: le_trans (@real_seminorm_absolute_difference R H op
    (euclidean_operator_norm_is_norm R n n).1 _ _) _.
  have difference : ((set_val S : H)-T)-((set_val U : H)-T) = (set_val S : H)-set_val U.
    by apply: (addIr ((set_val U : H)-T)); rewrite subrK addrA subrK.
  rewrite difference metric_subset_distanceE inner_metric_distanceE.
  exact: (allard_2_2_norm_comparison P P basis _).1.
- exact: (@subclosed_compact G (@real_function_support R G menne_defect_plane_tilt) setT
    (@real_function_support_closed R G menne_defect_plane_tilt)
    (@projection_grassmann_compact R n m) (subsetT _)).
Qed.

Definition menne_defect_tilt_measure (V : set GB -> \bar R) : set X -> \bar R :=
  varifold_weight (measure_with_density V (real_total_integrand
    (fun z : GB => menne_defect_plane_tilt z.2))).

Theorem menne_defect_good_region_jacobian (V : set GB -> \bar R)
    (variation : set X -> \bar R) (cylinder : set X) r epsilon :
  (m <= n)%N -> is_rectifiable_varifold V ->
  is_orthogonal_projection (@euclidean_inner_product R n)
    (@euclidean_inner_product R m) (hom_as_linear p) ->
  0 < r -> 0 <= epsilon -> 0 < 1 - m%:R * epsilon^+2 ->
  forall B, B `<=` menne_approximation_good_set (varifold_weight V) variation
      (menne_defect_tilt_measure V) m cylinder r epsilon ->
    (((1 - m%:R * epsilon^+2)%:E) * varifold_weight V B <=
      menne_defect_jacobian_measure p V B)%E.
Proof.
move=> dimension rectifiable_V projection_p positive_r nonnegative_e positive_c.
have tilt_nonnegative S : 0 <= menne_defect_plane_tilt S.
  exact: hom_operator_norm_nonnegative.
have good_ae := @menne_good_set_plane_tilt R m n V menne_defect_plane_tilt
  variation cylinder r epsilon dimension rectifiable_V menne_defect_plane_tilt_test
  tilt_nonnegative positive_r.
exact: (@menne_defect_jacobian_good_lower R m n p projection_p V _ epsilon
  rectifiable_V.1 nonnegative_e positive_c good_ae).
Qed.

End DefectGoodRegionJacobian.
