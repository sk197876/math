(** Allard (1972), end of the proof of 5.1(1), p. 445.
    In the two interval identities, the Lebesgue
    integrals cancel for the derivative of t f(t).
    What remains is the endpoint mass difference
    and the normal Stieltjes integral. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal lra ring.
From Federer Require Import RealMetricBackground LebesgueScalarMeasure
  CumulativeIntegrationByParts MeasureIntegralUP MeasureIntegralUniqueness SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialEndpointBalance.
Variables (R : realType) (k : nat).
Local Notation S := (real_line_metric R).
Local Notation lambda := (@lebesgue_scalar_measure R).
Variables (r s : R) (mu nu f : S -> R).
Local Notation rate t := (nu t/(t*mu t)).
Local Notation weighted t := (t*f t).
Local Notation derivative t := (weighted t*(rate t-k%:R/t)).

Lemma allard_radial_logarithmic_cancellation (t : S) :
  0 < t -> 0 < mu t ->
  mu t*derivative t = f t*(nu t-k%:R*mu t).
Proof.
move=> positive_t positive_mass.
have t_nonzero : t != 0 by rewrite (gt_eqF positive_t).
have mass_nonzero : mu t != 0 by rewrite (gt_eqF positive_mass).
have denom : t*mu t != 0 by rewrite mulf_neq0.
rewrite !mulrBr.
have first : mu t * (t*f t*(nu t/(t*mu t))) = f t*nu t.
  have -> : mu t * (t*f t*(nu t/(t*mu t))) =
      (f t*nu t)*((t*mu t)*(t*mu t)^-1) by ring.
  by rewrite mulfV // mulr1.
have second : mu t * (t*f t*(k%:R/t)) = f t*(k%:R*mu t).
  have -> : mu t * (t*f t*(k%:R/t)) = (f t*(k%:R*mu t))*(t*t^-1) by ring.
  by rewrite mulfV // mulr1.
by rewrite first second.
Qed.

Theorem allard_radial_endpoint_balance (I J K M : R) :
  0 < r -> (forall t : S, r <= t -> t < s -> 0 < mu t) ->
  is_measure_integral lambda
    (real_total_integrand (left_half_open_integrand r s (fun t => f t*(nu t-k%:R*mu t)))) I%:E ->
  is_measure_integral lambda
    (real_total_integrand (left_half_open_integrand r s (fun t => mu t*derivative t))) J%:E ->
  I+K-M = 0 ->
  K+J = weighted s*mu s-weighted r*mu r ->
  weighted s*mu s-weighted r*mu r = M.
Proof.
move=> r0 positive_mu integral_I integral_J distribution parts.
have same : left_half_open_integrand r s (fun t => mu t*derivative t) =
    left_half_open_integrand r s (fun t => f t*(nu t-k%:R*mu t)).
  apply: funext=> t; rewrite /left_half_open_integrand; case: ifP=> // /andP [rt ts].
  exact: (allard_radial_logarithmic_cancellation (lt_le_trans r0 rt) (positive_mu t rt ts)).
rewrite same in integral_J.
have eq_IJ := EFin_inj (measure_integral_unique integral_I integral_J).
rewrite -eq_IJ in parts; lra.
Qed.

End RadialEndpointBalance.
