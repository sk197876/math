(** do Carmo, Chapter 3, 2.11 and Chapter 7, 2.8. The shorter
    great-circle arc has unit speed and gives the angular upper
    bound for the spherical distance. *)
From mathcomp Require Import all_boot all_order all_algebra boolp lra
  classical_sets reals constructive_ereal topology.
From Federer Require Import TensorUP Bilinear Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric UnitSphereSpace RealMetricBackground ExtendedRealOrderTopology
  RealTrigonometryUP CircularTrigonometryUP CircularTrigonometrySealed CircularUnitVectors
  CircularUnitCurve LipschitzUP LipschitzBasic RiemannianCurveCost RiemannianDistanceUP
  RiemannianDistance FrozenTensorCurveLength MeasureUP MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP PartialFunctionBasic MeasureSubsetIntegral MeasureSubsetConstantIntegral
  SubsetIntegralAlmostAgreement MeasureIntegralBounds MeasureIntegralUniqueness
  IntervalBumpFunctions TopologicalBorel BorelRegularMeasureUP LebesgueScalarMeasure.
From Carmo1992 Require Import SphereAngles GreatCircleArcs.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SphereDistanceArcUpper.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation EM := (inner_metric_space hP).
Local Notation RM := (real_line_metric R).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hP).
Local Notation Sph := (@euclidean_unit_sphere_set R n).
Local Notation c := (@CircularTrigonometry.cosine R).
Local Notation s := (@CircularTrigonometry.sine R).
Local Notation ht := (@CircularTrigonometry.laws R).
Local Notation g := (fun _ : E => B).
Local Notation mu := (@lebesgue_scalar_measure R).
Local Notation hm := (lebesgue_scalar_is_measure R).

(** Source for [carmo_great_circle_cost]: the angular parameter
    measures actual length along the great circle in Chapter 3,
    2.11. The tensor-speed integrand has the constant value one. *)
Lemma carmo_great_circle_cost (x e : E) a b :
  Sph x -> Sph e -> B x e= 0 -> a <= b ->
  riemannian_curve_cost g (carmo_great_circle_curve x e) a b = ((b-a)%:E : \bar R).
Proof.
move=> hx he hOr hab.
pose C := carmo_great_circle_curve x e.
pose K : set RM := `[a,b].
pose F := partial_function_total (fun _ : RM => (1%:E : extended_real_line R)).
have hMeas : measure_measurable mu K := @borel_regular_borel_measurable R
  [the topologicalType of RM] mu hm (lebesgue_scalar_borel_regular R) K
  (closed_borel_set (@segment_closed_real R a b)).
have hI := @measure_nonnegative_constant_subset_integral R [the choiceType of RM]
  mu K (1%:E) hm hMeas (ltac:(by rewrite lee_fin)).
rewrite /K lebesgue_scalar_segment // mul1e in hI.
have hAE : measure_almost_everywhere_on mu K (partial_function_agreement F (riemannian_curve_speed g C)).
  apply: (measure_almost_everywhere_on_implication _ _ _).2.
  apply: (measure_almost_everywhere_mono hm _ (measure_almost_everywhere_true hm)).
  move=> t _ _.
  have [v [hv hvD]] := carmo_great_circle_velocity t hx he hOr.
  exists 1%:E; split; first by [].
  exists v; split; first exact hvD.
  by rewrite (frozen_tensor_speed_norm hP) hv.
have hInt := subset_integral_almost_agreement hm hAE hI.
exact: measure_upper_integral_unique (measure_upper_integral_specification _ _) hInt.2.1.
Qed.

(** Source for [carmo_spherical_distance_upper]: the actual
    shorter great-circle arc supplies a competitor of length
    equal to its central angle. This is the unit-sphere case
    of the arc construction used with Chapter 7, 2.8. *)
Theorem carmo_spherical_distance_upper (x y : EM) :
  (2 <= n)%N -> Sph x -> Sph y ->
  (riemannian_distance Sph g x y <= (carmo_sphere_angle x y)%:E)%E.
Proof.
move=> hn hx hy.
have [e [he [hOr hEnd]]] := carmo_sphere_arc_frame hn hx hy.
have [hTheta _] := carmo_sphere_angle_cosine hx hy.
pose theta := carmo_sphere_angle x y.
pose C := fun t : RM => (carmo_great_circle_curve x e t : EM).
have hC : is_riemannian_admissible_curve Sph x y C 0 theta.
  split; first exact hTheta.
  split.
  - apply: metric_lipschitz_of_bound.
    have hTwo : (0 <= 2 :> R) by lra.
    split; first exact hTwo.
    move=> t u _ _.
    rewrite inner_metric_distanceE /C /carmo_great_circle_curve.
    rewrite -(linB (hom_linear (carmo_great_circle_plane x e)))
      (carmo_great_circle_plane_norm _ hx he hOr).
    exact (@circular_unit_vector_lipschitz R t u).
  - split.
    + move=> t _; change (N (C t)= 1).
      rewrite /C /carmo_great_circle_curve (carmo_great_circle_plane_norm _ hx he hOr).
      exact: circular_unit_vector_norm.
    + split.
      * by rewrite /C carmo_great_circle_curveE
          (real_cosine_zero (circular_trig_basic ht)) (real_sine_zero (circular_trig_basic ht))
          scale1r scale0r addr0.
      * by rewrite /C carmo_great_circle_curveE -hEnd.
have hBound := riemannian_distance_curve_bound (riemannian_distance_laws Sph g x y) hC.
by rewrite /C (carmo_great_circle_cost hx he hOr hTheta) subr0 in hBound.
Qed.
End SphereDistanceArcUpper.
