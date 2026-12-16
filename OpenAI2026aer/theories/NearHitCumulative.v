(** OpenAI (2026), Proposition 4.3. The primitive
    of the localised source above a contact. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve.
From Federer Require Import MeasureIntegralUP MeasureIntegralUniqueness
  SummableRealFunctionUP MeasureSubsetIntegral LebesgueScalarMeasure.
From OpenAI2026aer Require Import InwardCalculus ContactInterval ContactPrimitive
  ContactPotential ContactTransfer.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section NearHitCumulative.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).

Local Notation I := (@aer_contact_integral R).
Local Notation int a b f v := (is_measure_subset_integral (@lebesgue_scalar_measure R) `[a,b]
  (real_total_integrand f) v%:E).

(** Source for [aer_near_hit_cumulative]: blueprint
    eq:ct:localized-cumulative and eq:ct:nearhit-bank.
    A continuous extension permits two-sided derivatives
    even at the endpoints of the interval. *)
Theorem aer_near_hit_cumulative (s rho : R) (F : R -> R) (G : line -> line) :
  0 < s -> continuous G -> (forall t, s <= t <= rho -> F t = G t) ->
  (forall v, s <= v <= rho -> exists z, 0 <= z /\ int s v F z) ->
  exists Z : R -> R, Z s = 0 /\
    forall v, s <= v <= rho -> [ /\ D Z v (F v), 0 <= Z v & int s v F (Z v) ].
Proof.
move=> sp cg same sign.
pose Z := fun t => I 0 t G - I 0 s G.
exists Z; split; first by rewrite /Z subrr.
move=> v it.
have [sv vr] := andP it.
have vp := lt_le_trans sp sv.
have [z [zp integ]] := sign v it.
have h := @aer_contact_interval_congr R F G s v z
  (fun t ht => same t (introT andP (conj (andP ht).1 (le_trans (andP ht).2 vr)))) integ.
have value := EFin_inj (measure_integral_unique h
  (@aer_contact_integral_value R s v G sv cg)).
have eqn : Z v = z.
  by rewrite /Z value -(@aer_contact_integral_cat R 0 s v G (ltW sp) sv cg); ring.
split; [|by rewrite eqn|by rewrite eqn].
have der := has_real_curve_derivative_subtract
  (@aer_contact_primitive_derivative R G v cg vp)
  (@aer_contact_constant_derivative R (I 0 s G) v).
by rewrite subr0 -(same v it) in der.
Qed.
End NearHitCumulative.
