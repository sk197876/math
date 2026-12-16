(** MK2, Lemma 3.9. The derivative curve lies in the spherical
    cap of angular radius t about its initial unit velocity. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealMetricBackground ExtendedRealOrderTopology
  RealNormUP NormedCurveDerivativeUP NormDifferentialUP NormDifferentialScalar
  NormHigherCurveDerivativeUP NormedPrimitiveCell NormDifferentialConvexBound
  CircularTrigonometryUP CircularTrigonometrySealed CircularCosineArcOrder
  UnitSphereSpace LipschitzUP LipschitzBasic RiemannianTensorUP RiemannianCurveCost RiemannianDistanceUP
  RiemannianDistance RiemannianConstantTensor RiemannianAdmissibleIntegral FrozenTensorCurveLength
  PartialFunctionUP MeasureUP MeasureSubsetIntegral SubsetIntegralUpperConstant
  BorelRegularMeasureUP TopologicalBorel IntervalBumpFunctions LebesgueScalarMeasure.
From MK2 Require Import PositiveCosineZero IntrinsicDistance IntrinsicDistanceLaws SphericalIntrinsicDistance.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section BendingCurveVelocity.
Variables (R : realType) (n : nat).
Local Notation X := R^o.
Local Notation E := (R_n R n).
Local Notation NX := (fun x : X => `|x|).
Local Notation hNX := (scalar_absolute_value_norm R).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation B := (@euclidean_inner_product R n).
Local Notation EM := (inner_metric_space hP).
Local Notation RM := (real_line_metric R).
Local Notation Sph := (@euclidean_unit_sphere_set R n).
Local Notation pi := (@mk2_pi R).
Local Notation c := (@CircularTrigonometry.cosine R).
Local Notation mu := (@lebesgue_scalar_measure R).
Local Notation hm := (lebesgue_scalar_is_measure R).
Local Notation g := (fun _ : E => B).

(** The closed intrinsic ball in the unit sphere equals the cap
    selected by the cosine of its angular radius, as in the
    first displayed identity in the proof of Lemma 3.9. *)
Lemma mk2_spherical_intrinsic_cap (u y : EM) t : (2 <= n)%N ->
  Sph u -> Sph y -> 0 <= t -> t <= pi ->
  (mk2_intrinsic_distance Sph y u <= t%:E)%E <-> c t <= B y u.
Proof.
move=> hn hu hy ht hPi.
have [hFin [h0 [hUpper hCos]]] := @mk2_3_8_spherical_intrinsic_distance R n y u hn hy hu.
pose rho := mk2_intrinsic_distance Sph y u.
change (rho = (fine rho)%:E) in hFin.
change ((rho <= t%:E)%E <-> c t <= B y u).
rewrite hFin lee_fin -hCos.
rewrite mk2_piE in hUpper hPi.
have hMinus : - @CircularTrigonometry.half_period R <= fine rho by lra.
have hArc := @circular_cosine_arc_order R (fine rho) t hMinus hUpper ht hPi.
rewrite (ger0_norm h0) in hArc.
exact (iff_sym hArc).
Qed.

(** Integrating the acceleration norm gives the first distance
    bound in the velocity estimate of the proof of 3.9. The
    input velocity field has the displayed actual differential. *)
Lemma mk2_bending_velocity_distance (v w : X -> E) (U : set X) (t : R) :
  0 <= t -> (forall z, 0 <= z <= t -> U z /\ N (v z)= 1 /\ N (w z)<= 1) ->
  (forall z, U z -> has_norm_differential NX N U v z (scalar_coefficient_linear_map (w z))) ->
  (mk2_intrinsic_distance Sph (v t) (v 0%R) <= riemannian_curve_cost g v 0%R t <= t%:E)%E.
Proof.
move=> ht hUW hD.
have hSegment (z : X) : (`[0,t] : set X) z -> U z.
  move=> hz; exact: (hUW z hz).1.
have hDerivativeBound z : 0 <= z <= t -> exists L : Hom X E,
    has_norm_differential NX N U v z L /\ (forall p, N (L p) <= 1 * NX p).
  move=> hz; exists (scalar_coefficient_linear_map (w z)); split.
  - exact: hD z (hUW z hz).1.
  - move=> p; change (N (p*:w z) <= 1 * `|p|).
    rewrite inner_normZ mul1r.
    have h := ler_wpM2l (normr_ge0 (p:R)) (hUW z hz).2.2.
    by rewrite mulr1 in h.
have hLip : @is_metric_lipschitz R [the metricType R of RM] [the metricType R of EM] `[0,t] v.
  apply: metric_lipschitz_of_bound.
  split; first exact ler01.
  move=> x y hx hy; rewrite inner_metric_distanceE real_line_metric_distanceE.
  exact (@norm_differential_convex_bound R X E NX N hNX hN U
    (fun z : X => 0 <= z <= t) v 1 (@scalar_closed_interval_inner_convex R 0 t) ler01 hDerivativeBound x y hx hy).
have hCurve : is_riemannian_admissible_curve Sph (v 0) (v t) v 0 t.
  split=> //; split=> //; split; last by [].
  move=> z hz; exact: (hUW z hz).2.1.
have hDistance := riemannian_distance_curve_bound (riemannian_distance_laws Sph g (v 0) (v t)) hCurve.
have [hi _] := riemannian_admissible_curve_finite_integral (riemannian_constant_tensor hP)
  (mk2_intrinsic_curve_ambient_admissible hCurve).
have hMeas : measure_measurable mu (`[0,t] : set RM) := @borel_regular_borel_measurable R
  [the topologicalType of RM] mu hm (lebesgue_scalar_borel_regular R) _
  (closed_borel_set (@segment_closed_real R 0 t)).
have hSpeed z j : (`[0,t] : set RM) z -> partial_function_graph (riemannian_curve_speed g v) z j ->
    (j <= 1%:E)%E.
  move=> hz [q [hq ->]].
  have [_ hDerivative] := (@norm_differential_real_source R E N hN U v z _).1
    (hD z (hSegment z hz)).
  change (has_normed_curve_derivative N v z (1*:w z)) in hDerivative.
  rewrite scale1r in hDerivative.
  have he := punctured_norm_limit_unique hN hq hDerivative.
  rewrite (frozen_tensor_speed_norm hP) he lee_fin; exact: (hUW z hz).2.2.
have hCost := @subset_integral_positive_constant_upper_bound R [the choiceType of RM]
  mu hm `[0,t] (riemannian_curve_speed g v) (riemannian_curve_cost g v 0 t) 1 hMeas ltr01 hSpeed hi.
apply/andP; split.
- rewrite (@mk2_intrinsic_distance_symmetric R n Sph (v t) (v 0)) mk2_intrinsic_distance_federer.
  exact hDistance.
- by rewrite lebesgue_scalar_segment // subr0 mul1e in hCost.
Qed.
End BendingCurveVelocity.
