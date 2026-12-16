(** Kolasiński, Lemma 9.12. The stationary cylinder in Xi(64s)
    has radius 192s. It lies inside the cylinder in tau(256s),
    whose squared tilt is recovered from the normalised excess. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets functions
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric MetricSubsetBackground
  MetricClosedBalls MeasureUP MeasureBasic MeasurePushforward MeasureDensity ContinuousRadonDensity
  SummableRealFunctionUP RealPower RealPowerHalfNatural.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation.
From MK2 Require Import HeightCylinderGeometry Section8TiltMeasures Section8LemmaSetting
  DecayCentredTilt DecayExcess DecayApproximationSetup.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonTiltScale.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variables (U : set X) (V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R).
Variable T : projection_grassmann R n k.
Local Notation C t := (@mk2_closed_cylinder R n k T (0%R:X) t t).
Local Notation tilt := (mk2_squared_tilt T (allard_local_to_ambient V)).

Theorem mk2_9_12_comparison_tilt_scale (s : R) :
  (2 <= k)%N -> 0 < s -> allard_local_varifold V ->
  @allard_local_total_first_variation R n k U V U = 0%E ->
  C (192*s) `<=` U -> (0 <= tilt (U `&` C (256*s)) < +oo)%E ->
  let tau := fine (@mk2_9_8_tau R k l U T (0%R:X) (256*s) V) in
  0 <= tau /\ (mk2_8_2_Xi T V (64*s) <= ((real_power (256*s) (k%:R/2)*tau)^+2)%:E)%E.
Proof.
move=> dim s0 is_V stationary included finite_tilt tau.
have scale : 3*(64*s) = 192*s by ring.
have compared : 3*(64*s) <= 256*s.
  have order : (192:R) <= 256 by rewrite ler_nat.
  rewrite scale; exact: (@ler_wpM2r R s (ltW s0) _ _ order).
have Xi_bound := @mk2_9_10_stationary_Xi_le_cylinder_tilt R k l U V T (64*s) (256*s)
  dim is_V stationary compared (ltac:(by rewrite scale)).
have radius0 : 0 < 256*s by rewrite mulr_gt0 ?ltr0n.
have [tau0 [_ squared]] := @mk2_9_8_normalised_excess_square R (256*s) k _ radius0 finite_tilt.
split; first exact: tau0.
by rewrite /tau /mk2_9_8_tau -squared; exact: Xi_bound.
Qed.

Theorem mk2_9_12_tau_upper (s epsilon : R) :
  0 < s -> 0 < epsilon -> allard_local_varifold V ->
  (tilt (@metric_closed_ball R X (0%R:X) (2*s)) <=
    ((((2:R)^+k*2)^-1*epsilon^+2)*(2*s)^+k)%:E)%E ->
  let tau := fine (@mk2_9_8_tau R k l U T (0%R:X) s V) in
  0 <= tau <= epsilon.
Proof.
move=> s0 epsilon0 is_V upper.
pose tau := fine (@mk2_9_8_tau R k l U T (0%R:X) s V).
change (is_true (0 <= tau <= epsilon)).
have measure_V := measure_pushforward_is_measure set_val is_V.1.
have measure_tilt : is_measure tilt.
  apply: (@measure_pushforward_is_measure R GB X pi).
  exact: (@measure_with_density_is_measure R GB _ measure_V _
    (@continuous_radon_density_nonnegative R GB _ measure_V (mk2_squared_tilt_weight T) (fun z => sqr_ge0 _))).
have included : U `&` C s `<=` @metric_closed_ball R X (0%R:X) (2*s).
  move=> z [_ Cz]; exact: (@mk2_9_7_closed_cylinder_enclosing_ball R k l T s z Cz).
have tilt_upper := le_trans (measure_mono measure_tilt included) upper.
have power0 : 0 < (2:R)^+k := exprn_gt0 k (ltr0n R 2).
have cancel : (((2:R)^+k*2)^-1*epsilon^+2)*(2*s)^+k = (epsilon^+2*s^+k)/2.
  rewrite exprMn invfM.
  have arrange : ((((2:R)^+k)^-1*2^-1)*epsilon^+2)*((2:R)^+k*s^+k) =
      ((2:R)^+k*((2:R)^+k)^-1)*((epsilon^+2*s^+k)/2) by ring.
  by rewrite arrange mulfV ?gt_eqF // mul1r.
rewrite cancel in tilt_upper.
have finite_tilt : (0 <= tilt (U `&` C s) < +oo)%E.
  by rewrite (measure_nonnegative measure_tilt) (le_lt_trans tilt_upper (ltry _)).
have [tau0 [_ recovered]] := @mk2_9_8_normalised_excess_square R s k _ s0 finite_tilt.
rewrite recovered lee_fin exprMn in tilt_upper.
have power_square : (real_power s (k%:R/2))^+2 = s^+k.
  by rewrite (@real_power_half_natural R s k s0) -exprM [(k*2)%N]mulnC exprM sqr_sqrtr ?ltW.
rewrite power_square in tilt_upper.
have s_power0 : 0 < s^+k := exprn_gt0 k s0.
have less_bound : (epsilon^+2*s^+k)/2 <= s^+k*epsilon^+2.
  rewrite [leRHS]mulrC ler_pdivrMr ?ltr0n // mulr_natr mulr2n lerDl.
  exact: mulr_ge0 (sqr_ge0 epsilon) (ltW s_power0).
have bound := le_trans tilt_upper less_bound.
move: bound; rewrite ler_pM2l // (ler_sqr tau0 (ltW epsilon0))=> tau_upper.
by rewrite /tau /mk2_9_8_tau tau0 tau_upper.
Qed.

End DecayComparisonTiltScale.
