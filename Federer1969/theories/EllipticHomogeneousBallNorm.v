(** Federer (1969), 5.2.3, pp. 536–537, and 5.2.5, p. 538:
    the homogeneous estimate in terms of the original
    finite local L² norms. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom Bilinear InnerProductUP InnerNorm InnerMetric HilbertFormCompactness
  RealNormUP GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions NormMetric NormRegularity CurrentMapDifferential SymmetricForms SymmetricOperatorNorm
  CoveringFamilyUP MetricClosedBalls BorelRegularMeasureUP
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral RestrictedIntegralIdentity
  MeasurableFunctionUP PartialFunctionBasic SummableRealFunctionUP ExtendedPositivePower
  RealPowerNaturalHausdorff EllipticL2 EllipticL2SquaredIntegral EllipticSystemForms
  ConstantEllipticHarmonic EllipticHomogeneousRadiusBound
  EllipticTestGradient EllipticLocalMeasurability.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HomogeneousBallNorm.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation N := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NR := (fun a : R^o => (`|a|)%R).
Local Notation T := (inner_metric_space hX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Variable U : set X.
Variable A : S_m H R^o 2.
Variables c M : R.
Variable f : X -> Y.
Variable b : T.
Variables r rho a p : R.
Local Notation Br := (metric_open_ball b r).
Local Notation BR := (metric_open_ball b rho).
Local Notation Df := (@current_map_differential R m k U f).
Local Notation DF := (fun x : T => (Df x : inner_metric_space hH)).
Local Notation F := (fun x : T => (f x : inner_metric_space hY)).

(** Source for [elliptic_homogeneous_ball_l2_estimate]: the
    homogeneous specialization of the ball-norm bound of
    Federer 5.2.3, p. 537. The same norms are used in the
    constant-coefficient argument in 5.2.5, p. 538. *)
Theorem elliptic_homogeneous_ball_l2_estimate :
  0 <= M -> (symmetric_operator_norm GH.1 NR A <= M%:E)%E ->
  is_strong_ellipticity_bound A c -> is_constant_elliptic_harmonic U A f ->
  0 < r -> r < rho -> BR `<=` [set x : T | U x] ->
  elliptic_ball_l2_norm b r (partial_function_total DF) = a%:E ->
  elliptic_ball_l2_norm b rho (partial_function_total F) = p%:E ->
  Num.sqrt c * a <= (Num.sqrt M * p) / (rho - r).
Proof.
move=> hM0 hM hStrong hHarm hr hGap hBR hNormD hNormF.
have hSmallU (x : T) (hx : Br x) : U x := @hBR x (lt_trans hx hGap).
have hGrad := elliptic_gradient_hilbert_continuous (hHarm.1 1%N).
have hMeasD := @elliptic_restricted_continuous_field_measurable R m H
  (@euclidean_hom_inner_product R m k) hH U Br Df hSmallU hGrad.
have hMeasF := @elliptic_restricted_continuous_field_measurable R m Y
  (@euclidean_inner_product R k) hY U BR f hBR (norm_class_continuous (hHarm.1 0%N)).
pose hm := euclidean_lebesgue_is_measure R m.
have hmr := measure_restrict_is_measure hm Br.
have hmR := measure_restrict_is_measure hm BR.
have ha0 : 0 <= a.
  have h := elliptic_l2_norm_nonnegative hmr hMeasD.
  change (is_true (0 <= elliptic_ball_l2_norm b r (partial_function_total DF))%E) in h.
  by rewrite hNormD lee_fin in h.
have hp0 : 0 <= p.
  have h := elliptic_l2_norm_nonnegative hmR hMeasF.
  change (is_true (0 <= elliptic_ball_l2_norm b rho (partial_function_total F))%E) in h.
  by rewrite hNormF lee_fin in h.
have hD := elliptic_total_l2_squared_integral hmr hMeasD.
have hF := elliptic_total_l2_squared_integral hmR hMeasF.
rewrite /elliptic_ball_l2_norm in hNormD hNormF.
rewrite hNormD /extended_positive_power (real_power_natural_exponent 2%N ha0) in hD.
rewrite hNormF /extended_positive_power (real_power_natural_exponent 2%N hp0) in hF.
have hBall s : measure_measurable mu (metric_open_ball b s).
  exact: (borel_regular_open_measurable (euclidean_lebesgue_borel_regular R m)
    (@metric_open_ball_open R T b s)).
have hSmall := (@restricted_integral_zero_extension_iff R T mu hm Br _ _ (hBall r)).1 hD.
have hLarge := (@restricted_integral_zero_extension_iff R T mu hm BR _ _ (hBall rho)).1 hF.
have hDist s : metric_open_ball b s = [set x : T | NX (x - b) < s].
  apply: funext=> x; apply: propext.
  change ((mdist b x < s) <-> (NX (x - b) < s)).
  by rewrite inner_metric_distanceE -opprB inner_normN.
rewrite (hDist r) in hSmall.
rewrite (hDist rho) in hBR hLarge.
exact: (@elliptic_homogeneous_gradient_estimate R m k U A c M f b r rho a p
  hM0 hM hStrong hHarm hr hGap hBR ha0 hp0 hSmall hLarge).
Qed.
End HomogeneousBallNorm.
