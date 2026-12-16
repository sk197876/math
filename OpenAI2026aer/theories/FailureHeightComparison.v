(** OpenAI (2026), Lemma 7.2. Comparison of heights on a finite interval. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve
  RealExponentialUP RealExponentialSealed RealExponentialLaws.
From OpenAI2026aer Require Import InwardCalculus InwardBarrier FrequencyBounds
  RadialDifferentiation FailureRates FailureDifferentials.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureHeightComparison.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation D := (@has_real_curve_derivative R).
Variables (m u : R) (P H : R -> R).

Variables (a b C K : R).
Local Notation iv := (fun x => a <= x <= b).
Local Notation rates := (@aer_failure_rates R m u P H).
Local Notation B := (Num.max (C+K) (E ((m+5)* K))).
Local Notation cost := (12+2* aer_energy_constant m B).

(** Source for [aer_failure_height_price]: blueprint eq:ce:limitfrequency.
    The price depends on the dimension, the ratio of
    the radii and the upper bound for P at the outer radius. *)
Definition aer_failure_height_price := E (cost* K+4* B).

(** Source for [aer_failure_height_comparison]: blueprint
    eq:ce:limitfrequency. Compare log H - 2P at the
    endpoints. The comparison uses the common derivative
    bound on the whole interval. *)
Theorem aer_failure_height_comparison :
    0 <= m -> 0 < a -> a <= b -> 1 <= C -> b <= K* a ->
    -1 <= P a -> P b < C -> 3072* u*(C+K) <= 1 ->
    0 < H a -> 0 < H b ->
    (forall x, iv x -> rates x) ->
    H b <= aer_failure_height_price * H a.
Proof.
move=> mn ap ab c1 bk pa pb pay ha hb diff.
have bound := @aer_failure_quotient R m u P H a b C K mn ap c1 bk pa pb pay diff.
have bn : 0 <= B by rewrite le_max; apply/orP; right; exact (ltW (real_exponential_positive laws _)).
have cn : 0 <= cost.
  have mul := mulr_ge0 bn (addr_ge0 mn (ler0n R 5)).
  have sq := sqr_ge0 (4* B+6).
  exact (addr_ge0 (ler0n R 12) (mulr_ge0 (ler0n R 2)
    (addr_ge0 (addr_ge0 sq mul) (ler0n R 4)))).
pose Z := fun r => L (H r)-2* P r.
have dy r (hr : iv r) : exists d, D Z r d /\ d <= cost/a.
  have [d [z [N [w [v [h [dp dz eqn eqh data]]]]]]] := diff r hr.
  exists (z-2* d); split.
  - exact (has_real_curve_derivative_subtract dz (real_curve_derivative_scale 2 dp)).
  have low := (andP hr).1.
  have rp := lt_le_trans ap low.
  have le := aer_failure_combination data (bound r hr).
  have ca := ler_wpM2l (divr_ge0 cn (ltW ap)) low.
  rewrite divfK ?(gt_eqF ap) // in ca.
  by rewrite -(ler_pM2l rp) mulrBr eqh [r*(2* d)]mulrCA eqn [r*(_/_)]mulrC;
    exact (le_trans le ca).
have upper := aer_upper_slope ab dy.
have high : cost/a*(b-a) <= cost* K.
  have le : b-a <= K* a by lra.
  have := ler_wpM2l (divr_ge0 cn (ltW ap)) le.
  by rewrite [K* a]mulrC mulrA divfK ?gt_eqF.
have ax := bound a (introT andP (conj (lexx _) ab)).
have bx := bound b (introT andP (conj ab (lexx _))).
move: ax bx; rewrite !ler_norml => /andP[la ua] /andP[lb ub].
have gap : L (H b) <= cost* K+4* B+L (H a) by
  rewrite /Z in upper; clear -upper high la ub; lra.
by move: gap; rewrite -real_exponential_order (real_exponential_logarithm laws hb)
  (real_exponential_add laws) (real_exponential_logarithm laws ha).
Qed.
End FailureHeightComparison.
