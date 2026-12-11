(** Giusti (2003), Theorems 2.12 and 2.13, pp. 64–66.
    Evaluate the scalar power integrals in the reversed order of integration. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import MeasureIntegralUP MeasureIntegralGraphEquivalence
  SummableRealFunctionUP SummableRealArithmetic MeasureIntegralAlmostEquality
  MeasureAlmostUP MeasureAlmostBasic LebesgueScalarMeasure
  RealSubsetIntegralGraph RealPower RealPowerDivision RealPowerSuccessor
  RealPowerRadialIntegral RealPowerReciprocalLimit HomogeneousAnnulusPolarSegment
  HomogeneousAnnulusPolarIntegrable ExtendedRealOrderLimit
  RealErrorOrderLimit RealScalarOrderLimits RealDifferenceOrderLimit
  RealIncreasingIntegralLimit
  LatticeL1ApproximationLaws.

From Giusti2003 Require Import MarcinkiewiczDistributionIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MarcinkiewiczPowerIntegral.
Variable R : realType.
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation hLeb := (@lebesgue_scalar_is_measure R).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).

Theorem giusti_2_12_upper_piece_power_integral (p s a gamma : R) :
  1 < s -> s < p -> 0 <= a -> 0 < gamma ->
  Int (fun t => real_power a s * positive_radius_power (p-s) (a/gamma) t)
    ((p-s)^-1 / real_power gamma (p-s) * real_power a p).
Proof.
move=> hs hsp ha hg.
have hp : 0 < p := lt_trans (lt_trans ltr01 hs) hsp.
have hps : 0 < p-s by rewrite subr_gt0.
have [->|haN] := eqVneq a 0.
- have hZero : (fun t => real_power (0:R) s * positive_radius_power (p-s) (0/gamma) t)
      = (fun _ : R => 0).
    apply: funext=> t; rewrite /positive_radius_power mul0r.
    case ht : (0 < t <= 0); last by rewrite mulr0.
    have /andP [ht0 ht1] : 0 < t <= 0 by rewrite ht.
    by move: (lt_le_trans ht0 ht1); rewrite ltxx.
  rewrite hZero.
  rewrite (real_power_zero_base (lt0r_neq0 hp)) mulr0.
  exact: (@real_total_zero_integral R R Leb hLeb).
have haP : 0 < a by rewrite lt_neqAle eq_sym haN ha.
have hRatio : 0 < a/gamma by rewrite divr_gt0.
have h := @positive_radius_power_integral R (p-s) (a/gamma) hps hRatio.
have hI := @real_total_integral_scale R R Leb hLeb _ _ (real_power a s) h.
have e : real_power a s*((p-s)^-1 * real_power (a/gamma) (p-s)) =
  (p-s)^-1 / real_power gamma (p-s) * real_power a p.
  rewrite (@real_power_division R a gamma (p-s) ha hg).
  have hPow : real_power a s*real_power a (p-s) = real_power a p.
    by rewrite -real_power_add_exponents_positive // addrC subrK.
  rewrite -hPow.
  ring.
by rewrite e in hI.
Qed.

Definition giusti_marcinkiewicz_upper_weight (p s a gamma t : R) :=
  if (0 < t) && (gamma*t < a) then real_power a s * real_power t (p-s-1) else 0.

Theorem giusti_2_12_strict_upper_piece_power_integral (p s a gamma : R) :
  1 < s -> s < p -> 0 <= a -> 0 < gamma ->
  Int (giusti_marcinkiewicz_upper_weight p s a gamma)
    ((p-s)^-1 / real_power gamma (p-s) * real_power a p).
Proof.
move=> hs hsp ha hg.
have h := @giusti_2_12_upper_piece_power_integral p s a gamma hs hsp ha hg.
apply: (@measure_integral_almost_equal R R Leb hLeb _ _ _ h).
apply: (measure_almost_everywhere_mono hLeb _
  (giusti_marcinkiewicz_scalar_off_point (a/gamma)))=> t ht.
exists (giusti_marcinkiewicz_upper_weight p s a gamma t)%:E.
split; last exact/real_total_integrand_graph.
rewrite real_total_integrand_graph /giusti_marcinkiewicz_upper_weight /positive_radius_power.
rewrite [gamma*t]mulrC -ltr_pdivlMr //.
have ht' : (t <= a/gamma) = (t < a/gamma) by rewrite le_eqVlt (negPf ht).
by rewrite ht'; case: ifP=> // _; rewrite mulr0.
Qed.

Definition giusti_marcinkiewicz_tail_power (p a t : R) :=
  if a <= t then real_power t (p-1) else 0.

Theorem giusti_2_13_negative_power_tail_integral (p a : R) :
  p < 0 -> 0 < a ->
  Int (giusti_marcinkiewicz_tail_power p a) ((-p)^-1 * real_power a p).
Proof.
move=> hp ha.
have hpN : p != 0 by apply/eqP=> h; move: hp; rewrite h ltxx.
pose b n := a+n.+1%:R.
pose f n t := if a <= t <= b n then real_power t (p-1) else 0.
pose c n := p^-1*(real_power (b n) p-real_power a p).
have hNpos n : (0 : R) < n.+1%:R by rewrite ltr0n.
have hBpos n : 0 < b n := addr_gt0 ha (hNpos n).
have hBa n : a <= b n by rewrite /b lerDl ler0n.
have hBinc n : b n <= b n.+1 by rewrite /b lerD2l ler_nat.
have hn n t : 0 <= f n t by rewrite /f; case: ifP=> _; [exact: real_power_nonnegative|exact: lexx].
have hInc n t : f n t <= f n.+1 t.
  rewrite /f; case: ifP=> [/andP [haT htB]|_].
  - by rewrite haT (le_trans htB (hBinc n)).
  case: ifP=> _; [exact: real_power_nonnegative|exact: lexx].
have hPt t : extended_order_limit (fun n => (f n t)%:E)
    (giusti_marcinkiewicz_tail_power p a t)%:E.
  case: (leP a t)=> ht.
  - have hT0 := ltW (lt_le_trans ha ht).
    pose j := Num.bound t.
    have htJ : t < j%:R := archi_boundP hT0.
    have hEvt n : (j<=n)%N -> f n t = giusti_marcinkiewicz_tail_power p a t.
      move=> hj.
      have h : j%:R <= b n.
        apply: le_trans (_ : j%:R <= (n.+1%:R : R)) _.
        + by rewrite ler_nat; exact: leq_trans hj (leqnSn n).
        by rewrite /b lerDr ltW.
      by rewrite /f /giusti_marcinkiewicz_tail_power ht (le_trans (ltW htJ) h).
    split=> z hz; exists j=> n hj; by rewrite hEvt.
  have hN : (a <= t) = false by rewrite leNgt ht.
  have hF n : f n t = 0 by rewrite /f hN.
  have hTail : giusti_marcinkiewicz_tail_power p a t = 0 by rewrite /giusti_marcinkiewicz_tail_power hN.
  rewrite hTail.
  split=> z hz; exists 0%N=> n hn'; by rewrite hF.
have hI n : Int (f n) (c n).
  have h := @real_power_segment_integral R p a (b n) hpN ha (hBa n).
  apply: ((@real_subset_integral_total R R Leb `[a,b n]
    (fun t => real_power t (p-1)) (f n) (c n)%:E _ _).1 h).
  - move=> t; rewrite /= in_itv /= => ht.
    by rewrite /f ht.
  move=> t ht.
  have hN : (a <= t <= b n) = false.
    apply/negP=> hT; apply: ht.
    by rewrite /= in_itv /=.
  by rewrite /f hN.
have hNeg : 0 < -p by rewrite oppr_gt0.
have hpLim : extended_order_limit (fun n => (real_power (b n) p)%:E) 0.
  have hRef := @positive_real_power_reciprocal_limit R (-p) hNeg.
  apply: (@real_integral_error_comparison_limit R (fun n => real_power (b n) p)
    (fun n => real_power (n.+1%:R)^-1 (-p)) 0).
  - move=> n.
    have hBi : (b n)^-1 <= (n.+1%:R : R)^-1.
      rewrite lef_pV2.
      + by rewrite /b lerDr ltW.
      + exact: (hBpos n).
      + exact: (hNpos n).
    have hBi0 : 0 <= (b n)^-1 by rewrite invr_ge0 (ltW (hBpos n)).
    rewrite subr0 (ger0_norm (real_power_nonnegative _ _)).
    rewrite (@real_power_inverse_exponent R (b n) p (hBpos n))
      -real_power_inverse_base //.
    exact: (@real_power_monotone R _ _ _ hBi0 hBi hNeg).
  exact hRef.
have hLim := @real_affine_order_limit R (fun n => real_power (b n) p) 0
  p^-1 (-(p^-1*real_power a p)) hpLim.
rewrite mulr0 addr0 in hLim.
have eC : (fun n => ((-(p^-1*real_power a p))+p^-1*real_power (b n) p)%:E) =
    (fun n => (c n)%:E).
  apply: funext=> n.
  by rewrite /c mulrBr addrC.
rewrite eC -mulNr -invrN in hLim.
exact: (@real_nonnegative_increasing_integral_limit R R Leb hLeb f
  (giusti_marcinkiewicz_tail_power p a) _ _ hn hInc hPt hI hLim).
Qed.
Definition giusti_marcinkiewicz_lower_weight (p r a gamma t : R) :=
  if (0 < t) && (a <= gamma*t) then real_power a r * real_power t (p-r-1) else 0.

Theorem giusti_2_13_lower_piece_power_integral (p r a gamma : R) :
  1 < p -> p < r -> 0 <= a -> 0 < gamma ->
  Int (giusti_marcinkiewicz_lower_weight p r a gamma)
    ((r-p)^-1 / real_power gamma (p-r) * real_power a p).
Proof.
move=> hp hpr ha hg.
have hr : 0 < r := lt_trans (lt_trans ltr01 hp) hpr.
have hDiff : p-r < 0 by rewrite subr_lt0.
have [->|haN] := eqVneq a 0.
- have e : giusti_marcinkiewicz_lower_weight p r 0 gamma = (fun _ : R => 0).
    apply: funext=> t; rewrite /giusti_marcinkiewicz_lower_weight.
    by case: ifP=> // _; rewrite (real_power_zero_base (lt0r_neq0 hr)) mul0r.
  rewrite e (real_power_zero_base (lt0r_neq0 (lt_trans ltr01 hp))) mulr0.
  exact: (@real_total_zero_integral R R Leb hLeb).
have haP : 0 < a by rewrite lt_neqAle eq_sym haN ha.
have hRatio : 0 < a/gamma by rewrite divr_gt0.
have h := @giusti_2_13_negative_power_tail_integral (p-r) (a/gamma) hDiff hRatio.
have hI := @real_total_integral_scale R R Leb hLeb _ _ (real_power a r) h.
have e : giusti_marcinkiewicz_lower_weight p r a gamma =
    (fun t => real_power a r * giusti_marcinkiewicz_tail_power (p-r) (a/gamma) t).
  apply: funext=> t.
  rewrite /giusti_marcinkiewicz_lower_weight /giusti_marcinkiewicz_tail_power
    -[gamma*t]mulrC -ler_pdivrMr //.
  case ht : (a/gamma <= t); last by rewrite andbF mulr0.
  have ht' : a/gamma <= t by rewrite ht.
  by rewrite (lt_le_trans hRatio ht').
rewrite e.
have hE : real_power a r*((-(p-r))^-1 * real_power (a/gamma) (p-r)) =
    (r-p)^-1 / real_power gamma (p-r) * real_power a p.
  rewrite opprB (@real_power_division R a gamma (p-r) ha hg).
  have hPow : real_power a r*real_power a (p-r) = real_power a p.
    by rewrite -real_power_add_exponents_positive // addrC subrK.
  rewrite -hPow.
  ring.
by rewrite hE in hI.
Qed.
End MarcinkiewiczPowerIntegral.
