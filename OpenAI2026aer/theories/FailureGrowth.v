(** OpenAI (2026), Lemma 7.2. Comparison at the endpoints including zero height. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve
  RealExponentialUP RealExponentialSealed RealExponentialLaws.
From OpenAI2026aer Require Import InwardCalculus InwardBarrier FrequencyBounds
  RadialDifferentiation FailureRates FailureMoments
  FailureHeightComparison FailurePath.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureGrowth.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation D := (@has_real_curve_derivative R).
Variables (m u e t : R) (A H : R -> R).
Local Notation V := (fun x => H x+t).
Local Notation P := (fun x => A x/V x).

Variables (a b C K : R).
Local Notation iv := (fun x => a <= x <= b).
Local Notation path := (@aer_failure_path R m e A H).
Local Notation price := (@aer_failure_height_price R m C K).

(** Source for [aer_failure_growth]: blueprint eq:ce:limitfrequency.
    The price is uniform in the additive perturbation t.
    The same argument applies if H has zeros. *)
Theorem aer_failure_growth :
    0 <= m -> 0 < a -> a <= b -> 1 <= C -> b <= K* a ->
    0 <= u <= 1/100 -> 3072* u*(C+K) <= 1 ->
    0 < t -> e <= u* t -> -t <= A a -> A b <= C* H b ->
    (forall x, iv x -> path x) ->
    H b <= price * (H a+t).
Proof.
move=> mn ap ab c1 bk us pay tp et start last tests.
have hn x (ix : iv x) : 0 <= H x.
  have [d [z [N [W [_ _ data]]]]] := tests x ix.
  exact (aer_failure_height_nonnegative data).
have ha := hn a (introT andP (conj (lexx _) ab)).
have hb := hn b (introT andP (conj ab (lexx _))).
have va : 0 < V a by lra.
have vb : 0 < V b by lra.
have pa : -1 <= P a by rewrite ler_pdivlMr //; lra.
have pb : P b < C.
  have pos := mulr_gt0 (lt_le_trans ltr01 c1) tp.
  by rewrite ltr_pdivrMr //; lra.
have rates x (ix : iv x) := @aer_failure_path_rates R m u e t A H x us tp et (tests x ix).
have le := @aer_failure_height_comparison R m u P V a b C K
  mn ap ab c1 bk pa pb pay va vb rates.
apply: le_trans _ le; by lra.
Qed.
End FailureGrowth.
