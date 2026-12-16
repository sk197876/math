(** MK2, Lemma 9.12. Convert the two estimates of 7.6 and
    the gradient bound of 8.2 into the comparison derivative
    bounds, and apply the derivative bound on the convex
    four-scale ball to obtain its Lipschitz bound. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal lra ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric EuclideanHomOperator
  HomSpaceTopology MetricClosedBalls CoveringFamilyUP InnerClosedBallConvex NormDifferentialConvexBound
  CurrentMapDifferential NormRegularity NormDifferentialUP
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearNorm
  RegularityStatement HoQualitative HoStatement RealPower.
From MK2 Require Import AreaSchauderFinalEstimate DecaySetupScalars
  DecaySolutionDerivativeBounds DecaySolutionTiltScaling.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySolutionSlopes.
Variables (R : realType) (k l : nat).
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Local Notation X := (inner_metric_space (IP k)).
Local Notation ZN j := (@ContinuousMultilinear.norm R j (E k) (E l) (N k) (N l) (hN k) (hN l)).
Local Notation onorm := (@euclidean_operator_norm R k l).
Local Notation OM := (real_norm_metric_space (@euclidean_operator_norm_is_norm R k l)).
Variables (u : E k -> E l) (s : R).
Local Notation rho := (32*s).
Local Notation U := (@metric_open_ball R X (0:X) rho).
Local Notation B r := (@metric_closed_ball R X (0:X) r).
Local Notation D := (@current_map_differential R k l U u).
Local Notation D2 := (@regularity_jet R k (E l) _ (IP l) U u 2%N).
Local Notation q := ((k%:R:R)/2).

Theorem mk2_9_12_comparison_solution_slopes (Gamma0 Gamma2 Gamma8 energy tilt eps Lambda slope : R) :
  (0 < k)%N -> 0 < s -> 0 <= Lambda ->
  0 <= Gamma0 -> 0 <= Gamma2 -> 0 <= Gamma8 ->
  norm_class_all_orders (hN k) (hN l) U u ->
  (@ho_scaled_norm R X OM onorm D (B (rho/4)) rho (1/2) <=
    (Gamma0*real_power rho (-q)*energy)%:E)%E ->
  (@mk2_7_6_sixteenth_ball_sum R k l u (0%R:X) rho 2 <=
    (Gamma2*real_power rho (-q)*energy)%:E)%E ->
  energy <= Gamma8*real_power (256*s) q*tilt -> tilt <= eps ->
  let Delta1 := @mk2_9_2_comparison_derivative_constant R k Gamma0 Gamma2 Gamma8 in
  Delta1*eps <= Lambda -> Delta1*eps <= slope ->
  (forall x y, B (4*s) x -> B (2*s) y ->
    onorm (D x)+rho*ZN 2%N (D2 y) <= Delta1*tilt) /\
  (forall x, B (4*s) x -> onorm (D x) <= slope) /\
  (forall x y, B (4*s) x -> B (4*s) y -> N l (u x-u y) <= Lambda*N k (x-y)).
Proof.
move=> k0 s0 Lambda0 G00 G20 G80 smooth low high energy_tilt tilt_eps Delta1 small slope_small.
have [scaled tilt_small] := @mk2_9_12_comparison_derivative_tilt_bound R k s Gamma0 Gamma2 Gamma8
  energy tilt eps k0 s0 G00 G20 G80 energy_tilt tilt_eps.
pose a := Gamma0*real_power rho (-q)*energy.
pose b := Gamma2*real_power rho (-q)*energy.
have [first second both] := @mk2_9_12_comparison_derivative_bounds R k l u s a b s0 low high.
have sum_bound : a+b <= Delta1*tilt.
  have same : a+b = (Gamma0+Gamma2)*real_power rho (-q)*energy by rewrite /a /b; ring.
  by rewrite same.
have at_zero : B (2*s) (0:X).
  by change (is_true (mdist (0:X) (0:X) <= 2*s)); rewrite mdistxx mulr_ge0 ?ler0n ?ltW.
have rho0 : 0 < rho by rewrite mulr_gt0 ?ltr0n.
have nonnegative_second : 0 <= rho*ZN 2%N (D2 0).
  apply: mulr_ge0 (ltW rho0) _.
  exact: (real_seminorm_nonnegative (continuous_multilinear_norm_is_norm (hN l)
    (@ContinuousMultilinear.laws R 2%N (E k) (E l) (N k) (N l) (hN k) (hN l))).1 _).
have first_tilt x : B (4*s) x -> onorm (D x) <= Delta1*tilt.
  move=> Bx; apply: le_trans _ (le_trans (both x 0 Bx at_zero) sum_bound).
  by rewrite lerDl.
split; first by move=> x y Bx By; exact: le_trans (both x y Bx By) sum_bound.
split; first by move=> x Bx; exact: le_trans (first_tilt x Bx) (le_trans tilt_small slope_small).
apply: (@norm_differential_convex_bound R (E k) (E l) (N k) (N l) (hN k) (hN l)
  U (B (4*s)) u Lambda (@inner_metric_closed_ball_convex R (E k) _ (IP k) 0 (4*s)) Lambda0).
move=> x Bx; exists (D x); split.
- apply: (@current_map_differential_actual R k l U u smooth).
  change (is_true (mdist (0:X) x < rho)).
  have compare : 4*s < rho by lra.
  exact: le_lt_trans Bx compare.
- move=> v.
  apply: le_trans (hom_operator_norm_bound (IP k) (IP l) (@coordinate_basisP R k) (D x) v) _.
  exact (@ler_wpM2r R (N k v) (inner_norm_nonnegative (IP k) v) _ _
    (le_trans (first_tilt x Bx) (le_trans tilt_small small))).
Qed.

End DecaySolutionSlopes.
