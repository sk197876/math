(** Federer (1969), 5.2.8(1), p. 544. The chart-oriented current
    of 4.1.31 fixes the global sign of the radial candidate. A compact
    test agreeing with the first coordinate on the closed ball has
    positive volume action; the negative radial candidate gives the
    opposite sign by the square of that coordinate on the sphere. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import Hom Bilinear GradedComponents GrassmannAbbreviations
  RealNormUP NormMetric InnerNorm HilbertFormCompactness EuclideanInnerProduct
  FiniteCoordinates EuclideanScalarCoordinateMaps CoordinateProjection
  CoveringFamilyUP MetricClosedBalls EuclideanSubmanifoldUP NormOpenDomainLaws SmoothCompactSet
  EuclideanNormClosedBalls EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  PartialFunctionUP MeasureUP MeasureIntegralUP MeasureSubsetIntegral PartialExtendedOrderLoci
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralComparison SummableRealFunctionUP
  SummableRealArithmetic LatticeL1ApproximationLaws SubsetIntegralArbitraryConstantLower
  HausdorffMeasure OpenSubspaceMeasure ExteriorGrading ExteriorHomogeneousProducts
  ExteriorPowers FiniteExteriorPowers AlternatingZero AlternatingPairing
  CurrentSpaces CurrentDualityCoefficients CurrentCoefficientNorms
  GaussGreenOrientationSealed BallRadialOrientationAlgebra BallRadialOrientingField
  BallRadialOrientationDichotomy CompactCoordinateTest GaussGreenCoordinateBoundary.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section BallOrientation.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variable j : nat.
Local Notation n := j.+1.
Local Notation X := (R_n R n).
Local Notation hip := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hip).
Local Notation hN := (inner_norm_real_norm hip).
Local Notation XT := (real_norm_metric_space hN).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun x (_ : True) => @norm_full_domain_interior R X N x).
Local Notation theta := (@current_test_value R h2 n Full hFull 0).
Local Notation mu := (@euclidean_lebesgue_measure R n).
Local Notation ax := (@coordinate_basis R n ord0).
Variable r : R.
Local Notation A := ([set x : X | N x < r]).
Local Notation S := (@closure XT A `\` A).
Local Notation T := [the topologicalType of set_type (S : set XT)].
Local Notation H := (@open_subspace_measure R XT S (@hausdorff_measure R XT j)).
Hypothesis hOpen : @open XT A.
Hypothesis hBound : @metric_set_bounded R XT A.
Hypothesis hNonempty : exists x, A x.
Hypothesis hConnected : @connected XT S.
Hypothesis hBoundary : @is_euclidean_submanifold R n j 1 S.
Local Notation zeta := (@GaussGreenOrientation.value R h2 j A hOpen hBound hNonempty hConnected hBoundary).
Local Notation radial := (@ball_radial_field R h2 j S r).

(** Source for [ball_radial_boundary_orientation]: the exact outward
    orientation in the ball-boundary identity of 5.2.8(1), p. 544.
    The signed current test uses the negative-half-box orientation of
    4.1.31 and the complementary-degree convention of 4.1.33. *)
Theorem ball_radial_boundary_orientation :
  (0 < j)%N -> 0 < r -> S = [set x | N x = r] -> zeta = radial.
Proof.
move=> hj hr hS.
have [hSame|hOpp] := @ball_radial_orientation_dichotomy R h2 j r hOpen hBound
  hNonempty hConnected hBoundary hj hr hS; first exact hSame.
exfalso.
pose K := @Build_smooth_compact_set R X N hN Full (metric_closed_ball (0 : XT) r)
  (fun _ _ => Logic.I) (@euclidean_norm_closed_ball_compact R n (0 : XT) r).
have hK x : N x <= r -> smooth_compact_carrier K x.
  move=> hx; change (metric_closed_ball (0 : XT) r x).
  rewrite euclidean_norm_closed_ballE; by change (N (x-0) <= r); rewrite subr0.
have [phi [D [hD hOn]]] := @compact_coordinate_test R h2 n ord0 K.
have [a [hVol hSurf]] := @gauss_green_coordinate_boundary_action R h2 j A hOpen hBound
  hNonempty hConnected hBoundary ord0 phi D hD.
have hOne x (hx : A x) : D x ax = 1.
  rewrite (hOn x (hK x (ltW hx))).2.
  change (ax ord0 = 1); by rewrite /coordinate_basis ffunE eqxx.
have hLower := @subset_integral_arbitrary_positive_constant_lower R _
  mu (@euclidean_lebesgue_is_measure R n) A A (real_total_integrand (fun x => D x ax))
  a%:E 1 (fun _ hx => hx) ltr01.
have hValue x : A x -> exists y, partial_function_graph
    (real_total_integrand (fun x => D x ax)) x y /\ (0 <= y)%E.
  move=> hx; exists 1%E; split; first by apply/real_total_integrand_graph; rewrite hOne.
  exact: lee01.
have hAtLeast x y (hx : A x) : partial_function_graph
    (real_total_integrand (fun x => D x ax)) x y -> (1 <= y)%E.
  move=> /real_total_integrand_graph <-; by rewrite hOne.
have hMeasureBound := hLower hValue hAtLeast hVol.
rewrite mul1e in hMeasureBound.
have [p hp] := hNonempty.
have hPos := lt_le_trans (@euclidean_distribution_measure_open_positive R n A p hOpen hp) hMeasureBound.
rewrite lte_fin in hPos.
pose s := (-1 : R)^+j.
pose g (b : T) := pairing (zeta b) (form_reindex (subn1 n)
  (@current_duality_lower_coefficient R h2 n 1 (ltn0Sn j)
    ((zero_form_value (theta phi (set_val b)) : R) *: exterior_first_inclusion X ax))).
have hH : is_measure H := @open_subspace_measure_is_measure R XT S _
  (@hausdorff_measure_is_measure R XT j).
have hI := @real_total_integral_scale R T H hH g (s*a) s hSurf.
have hss : s*(s*a) = a by rewrite mulrA -expr2 /s sqrr_sign mul1r.
rewrite hss in hI.
have hNonpos (b : T) : s * g b <= 0.
  have hb : S (set_val b) := set_valP b.
  have hRadius : N (set_val b) = r by move: hb; rewrite {1}hS.
  have hLe : N (set_val b) <= r by rewrite hRadius.
  have hTheta := (hOn (set_val b) (hK _ hLe)).1.
  rewrite /g hOpp -[-radial b]scaleN1r (bilZl (@pairing_bilinear R X R^o j))
    /ball_radial_field ball_radial_orientation_coordinate_pairing hTheta.
  have hAxis : (r^-1 *: set_val b) ord0 = r^-1 * (set_val b ord0) by rewrite ffunE.
  rewrite hAxis.
  change (s * (-1 * (s * (set_val b ord0 * (r^-1 * set_val b ord0)))) <= 0).
  have hCancel (t : R) : s * (-1 * (s * t)) = -t.
    by rewrite mulN1r mulrN mulrA -expr2 /s sqrr_sign mul1r.
  rewrite hCancel oppr_le0 mulrCA -expr2.
  apply: mulr_ge0; last exact: sqr_ge0.
  by rewrite invr_ge0; exact: ltW hr.
have hOrder := @measure_integral_monotone R T H hH _ _ a%:E 0%E hI
  (@real_total_zero_integral R T H hH).
have hDom : measure_almost_everywhere H (partial_extended_le_locus
    (real_total_integrand (fun b => s*g b)) (real_total_integrand (fun _ : T => (0 : R)))).
  apply: (@measure_almost_everywhere_mono R T H hH setT _ _ (measure_almost_everywhere_true hH)).
  move=> b _; exists (s*g b)%:E,0%E; split; first by apply/real_total_integrand_graph.
  split; first by apply/real_total_integrand_graph.
  by rewrite lee_fin; exact: hNonpos.
have hBad := hOrder hDom.
by rewrite lee_fin leNgt hPos in hBad.
Qed.

(** Source for [ball_radial_boundary_coordinate_pairing]: the signed
    coordinate integrand for the actual oriented boundary of the ball
    in the divergence formula of 5.2.8(1), p. 544. *)
Corollary ball_radial_boundary_coordinate_pairing (i : 'I_n) (c : R) (b : T) :
  (0 < j)%N -> 0 < r -> S = [set x | N x = r] ->
  pairing (zeta b) (form_reindex (subn1 n)
    (@current_duality_lower_coefficient R h2 n 1 (ltn0Sn j)
      (c *: exterior_first_inclusion X (@coordinate_basis R n i)))) =
  (-1 : R)^+j * (c * (r^-1 * set_val b i)).
Proof.
move=> hj hr hS; rewrite (ball_radial_boundary_orientation hj hr hS).
by rewrite /ball_radial_field ball_radial_orientation_coordinate_pairing ffunE.
Qed.
End BallOrientation.
