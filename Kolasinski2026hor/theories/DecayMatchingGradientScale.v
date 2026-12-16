(** Kolasiński, Lemma 9.22, equation (ks-est). Normalise the
    good-base square integral and the Lipschitz bound on its
    complement by the same radius. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import MeasureUP MeasureAlmostUP MeasureIntegralUP MeasureSubsetIntegral
  MeasureRestriction TotalScalarLpUP TotalScalarLpFiniteSeminorm SummableRealFunctionUP
  RealPower RealPowerContinuity RealPowerHalfNatural.
From MK2 Require Import DecayMatchingGradientIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayMatchingGradientScale.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (m Q : nat).
Variables (U E : set X) (g : X -> R).
Local Notation rho := (measure_restrict mu U).
Local Notation norm := (finite_total_scalar_lp_norm rho (2:R)%:E g).

Theorem mk2_9_22_normalised_matching_gradient (s a b psi : R) :
  0 < s -> 0 <= a -> 0 <= b -> 0 <= psi -> is_measure mu ->
  measure_measurable mu U -> measure_measurable mu E -> E `<=` U ->
  mu (U `\` E) = b%:E -> total_scalar_lp rho (2:R)%:E g -> (forall x, 0 <= g x) ->
  is_measure_subset_integral mu E (real_total_integrand (fun x => (g x)^+2)) a%:E ->
  measure_almost_everywhere_on mu (U `\` E) [set x | g x <= 2] ->
  a <= 2*Q%:R*s^+m*psi^+2 ->
  real_power s (-(m%:R/2))*norm <=
    Num.sqrt (2*Q%:R)*psi + 2*(real_power s (-(m%:R/2))*Num.sqrt b).
Proof.
move=> s0 a0 b0 psi0 measure_mu measured_U measured_E inside volume g_L g0 integral bounded tilt.
have two0 : 0 <= (2:R) by rewrite ler0n.
have estimate := @mk2_9_22_matching_gradient_integral_almost R X mu U E g a b 2
  measure_mu measured_U measured_E inside a0 b0 two0 volume g_L g0 integral bounded.
pose t := real_power s (-(m%:R/2)).
have t0 : 0 <= t := real_power_nonnegative _ _.
have scaled := ler_wpM2l t0 estimate.
rewrite mulrDr in scaled; apply: le_trans scaled _.
have first : t*Num.sqrt a <= Num.sqrt (2*Q%:R)*psi.
  have Q0 : (0:R) <= 2*Q%:R by rewrite mulr_ge0 ?ler0n.
  have radius0 : 0 <= s^+m := exprn_ge0 _ (ltW s0).
  have root_order : Num.sqrt a <= Num.sqrt (2*Q%:R*s^+m*psi^+2).
    by rewrite ler_sqrt ?a0 ?(le_trans a0 tilt).
  have upper := ler_wpM2l t0 root_order.
  rewrite (@sqrtrM R _ _ (mulr_ge0 Q0 radius0)) (@sqrtrM R _ _ Q0) sqrtr_sqr (ger0_norm psi0) in upper.
  have cancel : t*Num.sqrt (s^+m) = 1.
    have root_radius : Num.sqrt (s^+m) = real_power s (m%:R/2).
      rewrite real_power_half_natural //.
      elim: m=> [|j IH]; first by rewrite !expr0 sqrtr1.
      by rewrite !exprS (@sqrtrM R _ _ (ltW s0)) IH.
    rewrite /t root_radius real_power_negative_exponent // mulVf //.
    by rewrite gt_eqF ?real_power_strictly_positive.
  have regroup : t*(Num.sqrt (2*Q%:R)*Num.sqrt (s^+m)*psi) =
      (t*Num.sqrt (s^+m))*(Num.sqrt (2*Q%:R)*psi) by ring.
  by rewrite regroup cancel mul1r in upper.
rewrite mulrCA; exact: lerD first (lexx _).
Qed.

End DecayMatchingGradientScale.
