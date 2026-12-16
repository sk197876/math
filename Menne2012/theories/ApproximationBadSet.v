(** Menne (2012), Lemmas 3.14(2) and 5.7(2), pp. 16–17 and 28.
    The bad set records positive upper density and one of the
    two strict bad-ball alternatives. The three measures are
    the weight, first variation and integrated tilt. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import MetricClosedBalls MetricDensities
  MetricUpperDensityBorel MeasureDerivationContext MeasureUP MeasureBasic
  TopologicalBorel BorelFamilyBasic CountableOrderIntervals
  ExtendedRealOrderTopology RealPower RealPowerContinuity.
From Menne2012 Require Import BadBallMeasurability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BadSet.
Variables (R : realType) (X : metricType R).
Variables (mu variation tilt : set X -> \bar R) (m : nat).
Variables (cylinder : set X) (r gamma : R).
Local Notation Ball := (@metric_closed_ball R X).
Local Notation exponent := (1 - (m%:R : R)^-1).

Definition menne_variation_bad_ball (z : X) (rho : R) : Prop :=
  gamma * real_power (fine (mu (Ball z rho))) exponent <
    fine (variation (Ball z rho)).

Definition menne_tilt_bad_ball (z : X) (rho : R) : Prop :=
  gamma * fine (mu (Ball z rho)) < fine (tilt (Ball z rho)).

Definition menne_bad_ball_witness (z : X) (rho : R) : Prop :=
  menne_variation_bad_ball z rho \/ menne_tilt_bad_ball z rho.

Definition menne_approximation_bad_set : set X :=
  [set z | cylinder z /\ (0 < upper_metric_density m mu z)%E /\
    exists rho, 0 < rho < 2 * r /\ menne_bad_ball_witness z rho].

Definition menne_approximation_good_set : set X :=
  cylinder `\` menne_approximation_bad_set.

Local Lemma power_threshold_increasing p :
  0 <= gamma -> 0 <= p -> forall a b, 0 <= a -> a <= b ->
    gamma * real_power a p <= gamma * real_power b p.
Proof.
move=> hg hp a b ha hab; apply: ler_wpM2l=> //.
have [->|hn] := eqVneq p 0.
- by rewrite !real_power_zero_exponent.
- have hpos : 0 < p by rewrite lt_def hn hp.
  exact: real_power_monotone ha hab hpos.
Qed.

Local Lemma power_threshold_strict_right p :
  0 < gamma -> 0 <= p -> forall a c, 0 <= a ->
    gamma * real_power a p < c ->
    exists2 b, a < b & gamma * real_power b p < c.
Proof.
move=> hg hp a c ha hc.
have [p_zero|hn] := eqVneq p 0.
  exists (a+1); first by rewrite ltrDl.
  by rewrite !p_zero !real_power_zero_exponent in hc *.
have hpos : 0 < p by rewrite lt_def hn hp.
have bound : real_power a p < c / gamma.
  by rewrite ltr_pdivlMr // mulrC.
pose t := (real_power a p + c / gamma) / 2.
have lower_t : real_power a p < t by rewrite /t ltr_pdivlMr ?ltr0n //; lra.
have tc : t < c / gamma by rewrite /t ltr_pdivrMr ?ltr0n //; lra.
have ht : 0 <= t := le_trans (real_power_nonnegative a p) (ltW lower_t).
exists (real_power t p^-1).
- have reciprocal : 0 < p^-1 by rewrite invr_gt0.
  have estimate := @real_power_strict_monotone R
    (real_power a p) t p^-1 (real_power_nonnegative a p) lower_t reciprocal.
  by move: estimate; rewrite real_power_root_cancel.
- by rewrite real_power_inverse_power // mulrC -ltr_pdivlMr.
Qed.

Theorem menne_bad_good_sets_borel :
  is_derivation_measure mu -> is_derivation_measure variation ->
  is_derivation_measure tilt -> (0 < m)%N -> 0 < gamma ->
  borel_set cylinder ->
  borel_set menne_approximation_bad_set /\ borel_set menne_approximation_good_set.
Proof.
move=> hmu hvar htilt hm hg borel_C.
have exponent_nonnegative : 0 <= exponent.
  rewrite subr_ge0 invf_le1 ?ltr0n // ler1n; exact: hm.
have bV : borel_set [set z | exists rho, 0 < rho < 2 * r /\
    menne_variation_bad_ball z rho].
  apply: (@menne_bad_ball_locus_borel R X mu variation
    (fun a => gamma * real_power a exponent) (2 * r) hmu hvar).
  - exact: power_threshold_increasing (ltW hg) exponent_nonnegative.
  - exact: power_threshold_strict_right hg exponent_nonnegative.
have bT : borel_set [set z | exists rho, 0 < rho < 2 * r /\
    menne_tilt_bad_ball z rho].
  apply: (@menne_bad_ball_locus_borel R X mu tilt (fun a => gamma * a)
    (2 * r) hmu htilt).
  - by move=> a b _; apply: ler_wpM2l; exact: ltW hg.
  - move=> a c ha h; exists ((a + c / gamma) / 2).
    + have h' : a < c / gamma by rewrite ltr_pdivlMr // mulrC.
      rewrite ltr_pdivlMr ?ltr0n //; lra.
    + have h' : a < c / gamma by rewrite ltr_pdivlMr // mulrC.
      rewrite mulrC -ltr_pdivlMr // ltr_pdivrMr ?ltr0n //; lra.
have b_density : borel_set [set z | (0 < upper_metric_density m mu z)%E].
  have hBorel := @metric_upper_density_borel R X m mu (derivation_measure_law hmu).
  exact: (hBorel [set t : extended_real_line R | (0 < t)%E]
    (@order_strict_upper_ray_open _
      [the orderTopologicalType _ of order_topology (\bar R)] 0%E)).
have e : menne_approximation_bad_set =
    (cylinder `&` [set z | (0 < upper_metric_density m mu z)%E]) `&`
    ([set z | exists rho, 0 < rho < 2 * r /\ menne_variation_bad_ball z rho]
     `|` [set z | exists rho, 0 < rho < 2 * r /\ menne_tilt_bad_ball z rho]).
  apply/seteqP; split=> z.
  - move=> [hz [density_z [rho [scale [hv|ht]]]]].
    + by split; [split | left; exists rho].
    + by split; [split | right; exists rho].
  - move=> [[hz density_z] [[rho [scale hv]]|[rho [scale ht]]]].
    + by split; [|split; [|exists rho; split; [|left]]].
    + by split; [|split; [|exists rho; split; [|right]]].
have bB : borel_set menne_approximation_bad_set.
  rewrite e; apply: (borel_family_binary_intersection (borel_sets_family X)).
  - exact: (borel_family_binary_intersection (borel_sets_family X)
      borel_C b_density).
  - exact: (borel_family_binary_union (borel_sets_family X) bV bT).
by split; [exact: bB | exact: borel_set_difference borel_C bB].
Qed.
End BadSet.
