(** Allard (1972), end of the proof of 5.2(2)(b),
    p. 447. Apply the same Stieltjes integration by
    parts as in 5.1(1), with the primitive of
    k t^(-k-1). The terms containing the radial
    distribution cancel and t^(-k) m(t) is constant. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals ereal topology normedtype lra ring.
From Federer Require Import MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralUniqueness
  SummableRealFunctionUP SummableRealArithmetic MeasureCharacteristicIntegral
  CumulativeIntegrationByParts RealOrderTriangle RealCumulativeTriangleIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConicalNormalisedMass.
Variables (R : realType) (k : nat) (a b : R).
Variables (alpha beta : set R -> \bar R) (m : R -> R).
Local Notation h t := ((t^+k)^-1).
Local Notation F := (fun t => h a-h t).
Local Notation I := [set t : R | a < t /\ t <= b].
Local Notation L t := [set x : R | x < t].
Local Notation C t := [set x : R | x <= t].

Theorem allard_5_2_2_radial_normalised_mass :
  is_measure alpha -> is_measure beta -> a <= b ->
  (forall t, measure_measurable alpha (L t)) -> (forall t, measure_measurable beta (C t)) ->
  (forall t, a <= t -> t <= b -> alpha (L t) = (F t)%:E) ->
  (forall t, a <= t -> t <= b -> beta (C t) = (m t)%:E) ->
  (exists J : R,
    is_measure_integral beta (real_total_integrand (right_half_open_integrand a b (fun t => h t))) J%:E /\
    is_measure_integral alpha (real_total_integrand (left_half_open_integrand a b m)) J%:E) ->
  h a * m a = h b * m b.
Proof.
move=> measure_alpha measure_beta ab meas_alpha meas_beta value_alpha value_beta [J [beta_inverse alpha_m]].
have [I0 [J0 [beta_F [alpha_m' identity]]]] :=
  @cumulative_integration_by_parts R alpha beta measure_alpha measure_beta a b F m
    meas_alpha meas_beta ab value_alpha value_beta.
have equal_J : J0 = J := EFin_inj (measure_integral_unique alpha_m' alpha_m).
have measurable_I := @lower_closed_rays_right_interval R beta measure_beta meas_beta a b.
have mass_I := @lower_closed_interval_measure R beta measure_beta a b (m a) (m b)
  ab (meas_beta a) (value_beta a (lexx _) ab) (value_beta b ab (lexx _)).
pose ch := right_half_open_integrand a b (fun _ : R => 1).
have int_ch : is_measure_integral beta (real_total_integrand ch) (m b-m a)%:E.
  rewrite -mass_I.
  exact: (@measure_characteristic_integral R R beta measure_beta I ch (right_half_open_characteristic a b) measurable_I).
have weighted_ch := real_total_integral_scale measure_beta (h a) int_ch.
have diff := real_total_integral_subtract measure_beta weighted_ch beta_inverse.
have eq_diff : (fun t => h a*ch t-right_half_open_integrand a b (fun t => h t) t) =
    right_half_open_integrand a b F.
  by apply: funext=> t; rewrite /ch /right_half_open_integrand; case: ifP=> _; rewrite ?mulr0 ?mulr1 ?subrr.
rewrite eq_diff in diff.
have equal_I : I0 = h a*(m b-m a)-J := EFin_inj (measure_integral_unique beta_F diff).
rewrite equal_I equal_J /F in identity.
rewrite subrr mul0r subr0 in identity.
nra.
Qed.

End ConicalNormalisedMass.
