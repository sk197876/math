(** OpenAI (2026), Lemma 7.2. The two barriers for the quotient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve
  RealExponentialUP RealExponentialSealed RealExponentialLaws.
From OpenAI2026aer Require Import InwardCalculus InwardBarrier FrequencyBounds
  RadialDifferentiation FailureDifferentials FailureUpper FailureLower.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureRates.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation D := (@has_real_curve_derivative R).
Variables (m u : R) (P H : R -> R).

(** Source for [aer_failure_rates]: blueprint eq:ce:limitfrequency.
    The rates for P and the logarithm of H are measured
    with respect to the logarithm of the radius. *)
Definition aer_failure_rates r :=
  exists d z N w v h, [ /\ D P r d, D (fun s => L (H s)) r z,
    r* d = v-P r* h, r* z = h & aer_failure_differentials m u (P r) N w v h ].

Variables (a b C K : R).
Local Notation iv := (fun x => a <= x <= b).
Local Notation B := (Num.max (C+K) (E ((m+5)* K))).

(** Source for [aer_failure_quotient]: blueprint eq:ce:limitfrequency.
    Choose the precision from the outer bound and the ratio
    of the two radii. It is independent of the lower bound
    obtained for the height. *)
Theorem aer_failure_quotient :
    0 <= m -> 0 < a -> 1 <= C -> b <= K* a ->
    -1 <= P a -> P b < C -> 3072* u*(C+K) <= 1 ->
    (forall x, iv x -> aer_failure_rates x) ->
    forall x, iv x -> `|P x| <= B.
Proof.
move=> mn ap c1 bk pa pb pay diff x xx.
have upper : P x <= C+K.
  apply: (@aer_failure_upper R P a b C K ap c1 bk pb _ x xx).
  move=> r hr; have [d [z [N [w [v [h [dp _ eqn _ data]]]]]]] := diff r hr.
  exists d; split=> // mid.
  by rewrite eqn; exact (aer_failure_positive data mid pay).
have kn : 0 <= m+5 by lra.
have lower : -E ((m+5)* K) <= P x.
  apply: (@aer_failure_lower R P a b (m+5) K ap kn bk pa _ x xx).
  move=> r hr; have [d [z [N [w [v [h [dp _ eqn _ data]]]]]]] := diff r hr.
  exists d; split=> // neg.
  by rewrite eqn; exact (aer_failure_negative data neg).
rewrite ler_norml; apply/andP; split.
- apply: le_trans _ lower; by rewrite lerN2 le_max lexx orbT.
by apply: le_trans upper _; rewrite le_max lexx.
Qed.
End FailureRates.
