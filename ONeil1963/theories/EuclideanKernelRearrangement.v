(** O'Neil (1963), the fractional integration application
    of Theorem 2.6, p. 139. Compute the decreasing
    rearrangement of the order-one kernel from its ball
    distribution. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal num_normedtype pseudometric_normed_Zmodule normed_module set_interval ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNormedTopology
  EuclideanLebesgueDimensions EuclideanBallVolume ExtendedRealOrderTopology ExtendedRealBounds
  RealPower RealPowerContinuity RealPowerDivision RealPowerRadialIntegral RealPowerSuccessor
  LebesgueScalarMeasure EuclideanLebesgueBoxes MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness MeasureSubsetIntegral MeasureIntegralAlmostEquality
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension SummableRealFunctionUP SummableRealArithmetic.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage EuclideanOrderOneKernel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EuclideanKernelRearrangement.
Variables (R : realType) (m : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation d := ((m%:R-1):R).
Local Notation p := (m%:R/d).
Local Notation alpha := (@euclidean_unit_ball_volume R m).
Local Notation kernel := (fun z : E => real_power `|z| (-d)).

Theorem oneil_2_6_order_one_kernel_rearrangement (s : R) :
  (1 < m)%N -> 0 < s ->
  oneil_1_2_rearrangement Leb kernel s = (real_power (alpha/s) p^-1)%:E.
Proof.
move=> m1 s0.
have d0 : 0 < d by rewrite subr_gt0 ltr1n.
have m0 : 0 < (m%:R : R) by rewrite ltr0n; exact: ltn_trans (ltn0Sn 0) m1.
have p0 : 0 < p := divr_gt0 m0 d0.
have alpha0 := (@euclidean_unit_ball_volumeE R m).2.
have ratio0 := divr_gt0 alpha0 s0.
pose a := real_power (alpha/s) p^-1.
have a0 : 0 < a := real_power_strictly_positive _ ratio0.
have ap : real_power a p = alpha/s := @real_power_inverse_power R (alpha/s) p (ltW ratio0) p0.
have levels t : 0 < t -> ((s%:E <= oneil_1_2_distribution Leb kernel t)%E) = (t <= a).
  move=> t0.
  have tp0 := @real_power_strictly_positive R t p t0.
  rewrite (@oneil_2_6_order_one_kernel_distribution R m t m1 t0) lee_fin
    (@real_power_negative_exponent R t p t0) ler_pdivlMr //.
  rewrite (mulrC s) -ler_pdivlMr // -ap.
  exact: (@real_power_order_embedding R t a p (ltW t0) (ltW a0) p0).
apply/le_anti/andP; split.
- apply: extended_real_sup_least=> v [->|[t [t0 eligible] <-]].
  + by rewrite lee_fin ltW.
  rewrite lee_fin.
  case: (ltP 0 t)=> [positive|zero].
  - by move: eligible; rewrite levels.
  exact: le_trans zero (ltW a0).
apply: extended_real_sup_upper; right; exists a; last reflexivity.
by split; [exact: ltW a0|rewrite levels].
Qed.

Theorem oneil_2_6_order_one_kernel_rearranged_average (s : R) :
  (1 < m)%N -> 0 < s ->
  oneil_1_2_rearranged_average Leb kernel s =
    (real_power alpha p^-1*(1-p^-1)^-1*real_power s (-p^-1))%:E.
Proof.
move=> m1 s0.
have d0 : 0 < d by rewrite subr_gt0 ltr1n.
have d_m : d < (m%:R : R) by rewrite -[ltRHS]addr0 ltrD2l oppr_lt0 ltr01.
have p1 : 1 < p by rewrite ltr_pdivlMr // mul1r.
have p0 := lt_trans ltr01 p1.
pose q := p^-1.
have q1 : q < 1 by rewrite /q -[ltRHS]invr1 (@ltf_pV2 R _ _ p0 ltr01).
have gap : 0 < 1-q by rewrite subr_gt0.
have alpha0 := (@euclidean_unit_ball_volumeE R m).2.
pose c := real_power alpha q.
pose I := (`]0,s[%classic).
pose L := (@lebesgue_scalar_measure R).
have measure_L := lebesgue_scalar_is_measure R.
pose power := @positive_radius_power R (1-q) s.
have integral := @positive_radius_power_integral R (1-q) s gap s0.
have scaled := @real_total_integral_scale R R L measure_L power _ c integral.
pose star := (fun x : R => (oneil_1_2_rearrangement Leb kernel x : extended_real_line R)).
have cut : is_measure_subset_integral L I (partial_function_total star) (c*((1-q)^-1*real_power s (1-q)))%:E.
  apply: (@measure_integral_almost_equal R R L measure_L _ _ _ scaled).
  have almost : measure_almost_everywhere L (~` [set s]).
    rewrite /measure_almost_everywhere setCK /L; exact: lebesgue_scalar_singleton.
  apply: (@measure_almost_everywhere_mono R R L measure_L _ _ _ almost).
  move=> x not_s; exists (c*power x)%:E; split; first by rewrite real_total_integrand_graph.
  apply/partial_function_zero_extension_graph.
  case: (pselect (I x))=> inside.
  - left; split; first exact inside.
    have /andP[x0 xs] : 0 < x < s by move: inside; rewrite /I set_itvoo.
    change (star x = (c*power x)%:E).
    have exponent : 1-q-1 = -q by ring.
    rewrite /star /power /positive_radius_power x0 (ltW xs) /= exponent.
    rewrite (@oneil_2_6_order_one_kernel_rearrangement x m1 x0) -/q.
    have inverse0 : 0 <= x^-1 by rewrite invr_ge0 ltW.
    rewrite /c (@real_power_product R alpha x^-1 q (ltW alpha0) inverse0).
    by rewrite (@real_power_inverse_base R x q x0) (@real_power_negative_exponent R x q x0).
  right; split; first exact inside.
  have off : ~~ (0 < x <= s).
    apply/negP=> /andP[x0 xs]; apply: inside.
    rewrite /I set_itvoo; apply/andP; split; first exact x0.
    by rewrite lt_neqAle xs andbT; apply/eqP.
  by rewrite /power /positive_radius_power (negbTE off) mulr0.
have value := measure_upper_integral_unique (measure_upper_integral_specification _ _) cut.2.1.
rewrite /oneil_1_2_rearranged_average /measure_subset_upper_integral -/star -/I value -EFinM -/q -/c.
congr (_%:E).
rewrite real_power_add_exponents_positive // real_power_one_exponent ?ltW //.
have regroup : s^-1*(c*((1-q)^-1*(s*real_power s (-q)))) =
    (s^-1*s)*(c*(1-q)^-1*real_power s (-q)) by ring.
by rewrite regroup mulVf ?gt_eqF // mul1r.
Qed.

End EuclideanKernelRearrangement.
