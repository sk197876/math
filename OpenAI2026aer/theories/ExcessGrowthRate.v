(** OpenAI (2026), Lemma 5.2. Control from a future charge bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From Federer Require Import ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import ExcessComparison ExcessPayment ExcessRatio.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessGrowthRate.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).
Variables a b T K C : R.
Variables W f g : R -> R.
Local Notation path := (fun u => a <= u <= b).
Local Notation floor := (fun t => E (2*t-T/2)).
Local Notation H := (5*C*E (2*K)).

(** Source for [aer_excess_rate_law]: blueprint eq:ex:derivatives.
    Here f and g denote the first two logarithmic derivatives
    of Z. Only one dilation is needed in the second estimate. *)
Definition aer_excess_rate_law :=
  forall u, a <= u -> u+L 2 <= b ->
    [ /\ diff f u (g u), `|f u| <= C*(W u+E (2*u-T)) &
      `|g u| <= 2* `|f u| + C*W (u+L 2) ].

Hypotheses (tn : 0 <= T) (k2 : 2 <= K) (cn : 0 <= C)
  (rate : aer_excess_rate_law).

(** Source for [aer_excess_controlled_rate]: blueprint
    eq:ex:maximiser-bounds and eq:ex:derivatives. The same
    comparison applies with h equal to the charge at a
    maximiser and with h a multiple of the envelope. *)
Lemma aer_excess_controlled_rate (t u h : R) :
    a <= t -> t+2 <= b -> floor t <= h ->
    (forall v, t <= v <= b -> W v <= E (K*(v-t))*h) ->
    t <= u <= t+1 ->
    [ /\ diff f u (g u), `|f u| <= H*h & `|g u| <= H*h ].
Proof.
move=> at0 room low growth /andP[tu up].
have two : 0 < (2:R) by rewrite ltr0n.
have one : 1 <= (2:R) by rewrite ler1n.
have lp : 0 <= L 2 by rewrite -real_logarithm_one real_logarithm_order ?ltr01.
have le : L 2 <= 1.
  by have := real_exponential_tangent laws (L 2);
    rewrite (real_exponential_logarithm laws two); lra.
have hp := le_trans (ltW (real_exponential_positive laws _)) low.
have kn : 0 <= K by move: k2; lra.
have [der size slope] := @rate u (le_trans at0 tu) (ltac:(by lra)).
pose M := E (2*K)*h.
have bound v (tv : t <= v) (vt : v <= t+2) : W v <= M.
  have it := introT andP (conj tv (le_trans vt room)).
  apply: (le_trans (growth _ it)); apply: (ler_wpM2r hp).
  rewrite real_exponential_order [K*(v-t)]mulrC.
  exact (ler_wpM2r kn (ltac:(by lra) : v-t <= 2)).
have wu := bound u tu (ltac:(by lra)).
have w2 := bound (u+L 2) (ltac:(by lra)) (ltac:(by lra)).
have tail : E (2*u-T) <= M.
  apply: (le_trans _ (ler_wpM2l (ltW (real_exponential_positive laws _)) low)).
  by rewrite -(real_exponential_add laws) real_exponential_order; move: tn k2; lra.
have cm := mulr_ge0 cn (mulr_ge0 (ltW (real_exponential_positive laws (2*K))) hp).
have small := le_trans size (ler_wpM2l cn (lerD wu tail)).
have big := le_trans slope (lerD (ler_wpM2l (ler0n R 2) small) (ler_wpM2l cn w2)).
rewrite /M in small big; by split=> //; nra.
Qed.

(** Source for [aer_excess_controlled_increment]: blueprint
    ex:envelope. A bound for the logarithmic derivative on
    a fixed interval yields the required source comparison. *)
Theorem aer_excess_controlled_increment (t u h : R) :
    a <= t -> t+2 <= b -> floor t <= h ->
    (forall v, t <= v <= b -> W v <= E (K*(v-t))*h) ->
    t <= u <= t+1 -> f u <= f t + H*(u-t)*h.
Proof.
move=> at0 room low growth /andP[tu up].
have data v (it : t <= v <= u) := @aer_excess_controlled_rate t v h
  at0 room low growth (introT andP (conj (andP it).1 (le_trans (andP it).2 up))).
pose c := H*h.
pose Z := fun v => f v-c*v.
have derivative v (it : t <= v <= u) : diff Z v (g v-c).
  have [d _ _] := data _ it.
  exact (has_real_curve_derivative_subtract d (scalar_slope_actual_derivative c v)).
have decreasing : Z u <= Z t.
  apply: (@aer_excess_nonincrease R t u (Z : line -> line) tu
    (fun v it => real_derivative_continuous_at (derivative _ it)))=> v /andP[tv vu].
  have it := introT andP (conj tv (ltW vu)).
  exists (g v-c); split; last exact (derivative _ it).
  have [_ _ le] := data _ it.
  by rewrite subr_le0; exact (le_trans (ler_norm _) le).
rewrite /Z /c in decreasing; nra.
Qed.
End ExcessGrowthRate.
