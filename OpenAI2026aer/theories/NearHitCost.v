(** OpenAI (2026), Proposition 4.3. The error primitive at a
    proposed hit. All constants are fixed before the node. *)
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
From Federer Require Import RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SeparationEnvelope NearHitRates NearHitWeight
  NearHitCumulative NearHitScalar NearHitExclusion NearHitVertical.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports.

Section NearHitCost.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).

Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation c := (@aer_far_coefficient R).
Local Notation p := (@aer_near_hit_cost R).
Local Notation W := (@aer_near_hit_weight R).
Local Notation env := (@aer_separation_envelope R).
Local Notation H := (@aer_near_hit_range R).
Variables (C T : R) (F : R -> R) (J : R) (i : nat).
Local Notation U := (W J T i (p C T)).

(** Source for [aer_near_hit_primitive]: blueprint
    eq:ct:nearhit-cost. On the full comparison interval the
    derivative pays for the far tilt. At the initial scale
    the primitive is small relative to the energy of the hit. *)
Lemma aer_near_hit_primitive (s v rho : R) :
  0 <= C -> 2 <= L T -> (L T)^+201 <= T ->
  0 < s -> s <= v -> v <= H T*s ->
  (forall r, s <= r <= rho -> F r <= C * env J T i r) ->
  U s <= p C T * E 1 * (v^+2*env J T i v) /\
  forall r, s <= r <= rho -> 0 <= U r /\
    exists w, D U r w /\ w <= -(r*(c T * F r)).
Proof.
move=> cn big power sp sv early upper.
have x1 : 1 <= L T by lra.
have xp := lt_le_trans ltr01 x1.
have pp := divr_ge0 cn (exprn_ge0 58 (ltW xp)).
have [_ /andP[cp _] /andP[_ ht]] := @aer_near_hit_range_size R T big power.
split.
- exact (@aer_near_hit_weight_bound R J T i (p C T) s v pp sp (lt_le_trans sp sv)
    (le_trans early (ler_wpM2r (ltW sp) ht)) x1 power).
move=> r it; have rp := lt_le_trans sp (andP it).1.
split.
- rewrite (@aer_near_hit_weight_value R J T i _ _ rp).
  exact (mulr_ge0 pp (mulr_ge0 (sqr_ge0 _) (ltW (real_exponential_positive laws _)))).
eexists; split; first exact (@aer_near_hit_weight_derivative R J T i (p C T) r rp).
rewrite (@aer_near_hit_loss R C T xp) !mulNr lerN2.
have bound := ler_wpM2l (ltW rp) (ler_wpM2l cp (upper r it)).
apply: (le_trans bound).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_near_hit_threshold]: blueprint
    eq:ct:nearhit-cost and eq:ct:nearhit-surplus. No constant
    in the choice depends on the proposed hit. *)
Lemma aer_near_hit_threshold (Cs K B : R) :
  0 <= Cs -> 0 <= K -> 0 <= C -> 0 <= B ->
  exists x0 beta theta : R,
    [ /\ 2 <= x0, 0 < beta, 0 < theta <= 1/8, 8*beta*(Cs+1) = 1 &
      K*theta <= beta/2 /\ forall t : R, x0 <= L t -> (L t)^+201 <= t ->
        exists q : R, [ /\ 0 <= q, p C t * E 1 <= q, B/t <= q &
          2*q*(H t)^+2 <= beta*theta/8 ] ].
Proof.
move=> cs kp cn bn.
have [beta [theta [bp /andP[tp th] ident le]]] := @aer_near_hit_constants R Cs K cs kp.
pose a := beta*theta/8.
pose x0 := Num.max 2 (2*(C*E 1+B)/a).
have x2 : 2 <= x0 by rewrite /x0 le_max lexx.
exists x0,beta,theta; split=> //; first by rewrite tp th.
split=> // t xt power.
have ap := divr_gt0 (mulr_gt0 bp tp) (ltr0n R 8).
have /andP[x2' enough] : (2 <= L t) && (2*(C*E 1+B)/a <= L t).
  by rewrite -ge_max.
exact (@aer_near_hit_allowance R t C B a cn bn ap x2' power enough).
Qed.
End NearHitCost.
