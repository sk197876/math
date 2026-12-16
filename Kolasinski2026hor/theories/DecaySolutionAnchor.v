(** MK2, Lemma 9.12, eq:decay:graphs-pinning. The quadratic
    estimate on the comparison ball gives the anchor on the
    smaller ball using its exact volume. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal normedtype ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology
  EuclideanLebesgueDimensions EuclideanBallVolume MetricClosedBalls CoveringFamilyUP
  MeasureRestriction MeasureIntegralUP SummableRealFunctionUP RealPower RealPowerContinuity RealPowerNaturalHausdorff.
From MK2 Require Import DecaySolutionPinning.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySolutionAnchor.
Variables (R : realType) (k l : nat).
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation X := (inner_metric_space (IP k)).
Local Notation L := (@euclidean_lebesgue_measure R k).
Variables (v : E k -> E l) (s Lambda : R).
Local Notation B r := (@metric_open_ball R X (0:X) r).
Local Notation volume r := (fine (L (B r))).
Local Notation coefficient := (32 * real_power (16:R) (k%:R/2) * (1+6*Num.sqrt (k%:R:R))).

Theorem mk2_9_12_comparison_anchor_from_energy (b : R) :
  (0 < k)%N -> 0 < s -> 0 <= Lambda ->
  is_measure_integral (measure_restrict L (B (2*s)))
    (real_total_integrand (fun x => N l (v x)^+2)) b%:E ->
  b <= ((1+6*Num.sqrt (k%:R:R))*Lambda*(32*s))^+2 * volume (32*s) ->
  exists y, N k y < 2*s /\ N l (v y) <= coefficient*Lambda*s.
Proof.
move=> k0 s0 Lambda0 integral bound.
have big0 : 0 < 32*s by rewrite mulr_gt0 ?ltr0n.
have small0 : 0 < 2*s by rewrite mulr_gt0 ?ltr0n.
have mass r : 0 < r -> L (B r) = (euclidean_unit_ball_volume R k*r^+k)%:E.
  move=> r0.
  have ball : B r = [set z : X | `|z-(0:X)| < r].
    apply/seteqP; split=> z; by rewrite /metric_open_ball /= metric_sym
      inner_metric_distanceE inner_norm_topologyE.
  by rewrite ball (@euclidean_ball_measure R k (0:X) r r0).
have positive_volume r : 0 < r -> 0 < volume r.
  move=> r0; rewrite (mass r r0) /=.
  exact: mulr_gt0 (euclidean_unit_ball_volumeE R k).2 (exprn_gt0 k r0).
have small_volume0 := positive_volume _ small0.
have big_volume0 := positive_volume _ big0.
have ratio0 : 0 <= volume (32*s)/volume (2*s) by rewrite divr_ge0 ?ltW.
have ratio := @mk2_9_12_pinning_volume_ratio R k s k0 s0.
have square : (real_power (16:R) (k%:R/2))^+2 = volume (32*s)/volume (2*s).
  rewrite -ratio -(@real_power_natural_exponent R _ 2 (real_power_nonnegative _ _)).
  have half : (1/2:R) = (2:R)^-1 by rewrite div1r.
  by rewrite half real_power_inverse_power ?ltr0n.
have mass_ratio : (real_power (16:R) (k%:R/2))^+2 * volume (2*s) = volume (32*s).
  by rewrite square divfK // gt_eqF.
have coefficient0 : 0 <= coefficient*Lambda*s.
  have root0 := sqrtr_ge0 (k%:R:R).
  have six0 : 0 <= (6:R) by rewrite ler0n.
  have scale0 : 0 <= (32:R) by rewrite ler0n.
  have factor0 := addr_ge0 ler01 (mulr_ge0 six0 root0).
  have power0 := real_power_nonnegative (16:R) (k%:R/2).
  exact: mulr_ge0 (mulr_ge0 (mulr_ge0 (mulr_ge0 scale0 power0) factor0) Lambda0) (ltW s0).
have bound_small : b <= (coefficient*Lambda*s)^+2 * volume (2*s).
  apply: le_trans bound _.
  pose a := (1+6*Num.sqrt (k%:R:R))*Lambda*(32*s).
  pose p := real_power (16:R) (k%:R/2).
  have rearrange : coefficient*Lambda*s = a * p by rewrite /a /p; ring.
  change (a^+2 * volume (32*s) <= (coefficient*Lambda*s)^+2 * volume (2*s)).
  by rewrite rearrange (exprMn 2 a p) -(mulrA (a^+2) (p^+2) (volume (2*s))) mass_ratio.
have mass_small : L (B (2*s)) = (volume (2*s))%:E by rewrite (mass _ small0).
have [y [near_y at_y]] := @mk2_9_12_point_below_quadratic_mean R X L (B (2*s))
  (fun x => N l (v x)) _ b _ (euclidean_lebesgue_is_measure R k) mass_small small_volume0
  coefficient0 (fun x _ => inner_norm_nonnegative (IP l) _) integral bound_small.
exists y; split; last exact at_y.
by move: near_y; rewrite /metric_open_ball /= inner_metric_distanceE sub0r inner_normN.
Qed.

End DecaySolutionAnchor.
