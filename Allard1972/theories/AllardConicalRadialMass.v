(** Allard (1972), proof of 5.2(2)(b), p. 447.
    If the radial test of an angular restriction vanishes
    and its mass is bounded by a constant times the radius
    to the power k, the normalised radial mass is constant. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology normedtype lra.
From Federer Require Import RealMetricBackground RealNormUP NormRegularity
  NormDifferentialUP NormHigherCurveDerivativeUP CompactSupportFunctionUP
  MeasureUP RadonMeasureUP.
From Allard Require Import AllardWeakTopology AllardRadialCumulativeTest
  AllardConicalRadialDistribution AllardConicalRadialConstant
  AllardConicalNormalisedIdentity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConicalRadialMass.
Variables (R : realType) (k : nat) (b M : R).
Local Notation S := (real_line_metric R).
Local Notation KC := (@compactly_supported_continuous_functions R S).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation J := [set t : S | 0 < t < b].
Variable beta : set S -> \bar R.
Local Notation mass := (@allard_closed_ray_cumulative R beta).

Lemma allard_conical_radial_interval_open : open J.
Proof.
have equal : J = (`]0,b[%classic : set S).
  by apply/seteqP; split=> x; rewrite /= in_itv.
by rewrite equal; exact: interval_open.
Qed.

Theorem allard_5_2_2_radial_mass_constant_on_interval :
  (0 < k)%N -> 0 < b -> 0 < M ->
  is_measure beta -> is_radon_measure beta -> beta [set t : S | t < 0] = 0%E ->
  (forall r, 0 < r < b -> mass r <= M*r^+k) ->
  (forall (theta derivative : R^o -> R^o), norm_class_all_orders hAbs hAbs setT theta ->
    KC theta -> KC derivative -> real_function_support theta `<=` J ->
    (forall t, has_norm_differential abs abs setT theta t
      (scalar_coefficient_linear_map (derivative t))) ->
    radon_value beta (fun t : S => t*derivative t+k%:R*theta t) = 0) ->
  forall s t, 0 < s < b -> 0 < t < b -> (s^+k)^-1*mass s = (t^+k)^-1*mass t.
Proof.
move=> k0 b0 M0 measure_beta radon_beta negative_null bound stationarity.
have open_J := allard_conical_radial_interval_open.
have [d signed] := @allard_5_2_2_radial_signed_constant R k b beta
  b0 measure_beta radon_beta negative_null stationarity.
have d0 := @allard_5_2_2_radial_distribution_zero R k b d M beta
  k0 b0 M0 open_J measure_beta radon_beta negative_null bound signed.
move=> s t /andP [s0 sb] /andP [t0 tb].
have compare r u : 0 < r -> r < u -> u < b ->
    (r^+k)^-1*mass r = (u^+k)^-1*mass u.
  move=> r0 ru ub.
  apply: (@allard_5_2_2_radial_normalised_identity R k b beta r u
    k0 r0 ru ub open_J measure_beta radon_beta negative_null).
  move=> phi smooth compact inside.
  by rewrite (signed phi smooth compact inside) d0 mul0r.
case: (ltgtP s t)=> [st|ts|->].
- exact: compare s0 st tb.
- by symmetry; exact: compare t0 ts sb.
- by [].
Qed.

End ConicalRadialMass.
