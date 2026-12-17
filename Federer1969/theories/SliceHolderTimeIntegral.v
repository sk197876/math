(** Federer (1969), 4.3.10, pp. 447–448: the affine
    dilation in the transverse integral contributes t^-n.
    The resulting t^(delta-1) has integral 1/delta. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import RealPower RealPowerNaturalHausdorff RealPowerContinuity
  RealPowerDivision RealPowerSuccessor RealPowerRadialIntegral RealMetricBackground
  LebesgueScalarMeasure MeasureUP MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP MeasureIntegralUP MeasureIntegralAlmostEquality
  MeasureSubsetIntegral PartialZeroExtension SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [slice_holder_time_power_integral]: the last time
    integral in the proof of Federer 4.3.10, pp. 447–448.
    Apply the radial real-power integral used in 2.10.27, p. 191,
    and discard the Lebesgue-null singleton at zero. *)
Lemma slice_holder_time_power_integral (R : realType) (delta : R) :
  0 < delta -> is_measure_subset_integral (@lebesgue_scalar_measure R)
    `[0,1] (real_total_integrand (fun t => real_power t (delta-1))) (delta^-1)%:E.
Proof.
move=> hd.
pose mu := @lebesgue_scalar_measure R.
pose hm := lebesgue_scalar_is_measure R.
pose A := [set t : real_line_metric R | t \in `[(0:R),1]].
have h := @positive_radius_power_integral R delta 1 hd ltr01.
rewrite real_power_one_base mulr1 in h.
rewrite /is_measure_subset_integral.
apply: (measure_integral_almost_equal hm h).
have hNull : measure_almost_everywhere mu (~` [set (0 : R)]).
  by rewrite /measure_almost_everywhere setCK; exact: lebesgue_scalar_singleton.
apply: (measure_almost_everywhere_mono hm _ hNull)=> t ht.
exists (positive_radius_power delta 1 t)%:E; split.
  by apply/real_total_integrand_graph.
rewrite /positive_radius_power.
case: ifP=> htB.
- have /andP [ht0 ht1] := htB.
  have htI : A t.
    change (is_true (t \in `[(0:R),1])).
    by rewrite in_itv /= (ltW ht0) ht1.
  apply/partial_function_zero_extension_graph; left; split.
  + exact: htI.
  + by apply/real_total_integrand_graph.
- have htI : ~ A t.
    move=> hIn.
    change (is_true (t \in `[(0:R),1])) in hIn.
    have /andP [ht0 ht1] : 0 <= t <= 1 by move: hIn; rewrite in_itv.
    have ht' : 0 < t.
      rewrite lt_def ht0 andbT; apply/eqP=> he; apply: ht; exact: he.
    by rewrite ht' ht1 in htB.
  apply/partial_function_zero_extension_graph; right; split.
  + exact: htI.
  + by [].
Qed.

(** Source for [slice_holder_power_dilation]: the equality of
    powers in the last two lines of the estimate in Federer
    4.3.10, p. 447, with time and radius positive. *)
Lemma slice_holder_power_dilation (R : realType) n (t r delta : R) :
  0 < t -> 0 < r ->
  (t ^+ n)^-1 * real_power (t*r) (n%:R-1+delta) =
    real_power r (n%:R-1+delta) * real_power t (delta-1).
Proof.
move=> ht hr.
have hExp : -(n%:R : R) + (n%:R-1+delta) = delta-1.
  by rewrite !addrA addNr add0r addrC.
rewrite (@real_power_product R t r _ (ltW ht) (ltW hr)).
rewrite -(@real_power_natural_exponent R t n (ltW ht))
  -(@real_power_negative_exponent R t n%:R ht) mulrA.
by rewrite -(@real_power_add_exponents_positive R t _ _ ht) hExp mulrC.
Qed.

(** Source for [slice_holder_midpoint_power]: the final numeric
    equality in the proof of Federer 4.3.10, p. 448. *)
Lemma slice_holder_midpoint_power (R : realType) (d delta : R) :
  0 < d -> 4 * real_power (d/2) delta =
    real_power 2 (2-delta) * real_power d delta.
Proof.
move=> hd.
have h2 : (0 < 2 :> R) by rewrite ltr0n.
have h4 : 4 = (2:R)^+2 by rewrite expr2 -natrM.
rewrite (@real_power_division R d 2 delta (ltW hd) h2) mulrA mulrAC.
rewrite -(@real_power_negative_exponent R 2 delta h2) h4
  -(@real_power_two R 2 (ltW h2)).
by rewrite -(@real_power_add_exponents_positive R 2 2 (-delta) h2).
Qed.
