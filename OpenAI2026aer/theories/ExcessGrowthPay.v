(** OpenAI (2026), Lemma 5.2. Payment at a charge maximiser. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From Federer Require Import ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import ExcessComparison ExcessPayment ExcessRatio ExcessGrowthRate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessGrowthPay.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).
Variables K C P : R.
Local Notation H := (5*C*E (2*K)).

(** Source for [aer_excess_growth_payment]: blueprint ex:envelope.
    The fixed time increment depends only on the derivative
    and weighted scalar constants. The final estimate has
    the same constant at every controlled scale. *)
Theorem aer_excess_growth_payment :
    2 <= K -> 0 <= C -> 0 < P ->
    exists L0 : R, 1 <= L0 /\
    forall a b T Q (W A Z f g D Y : R -> R),
    0 <= T -> 1 <= Q -> @aer_excess_rate_law R a b T C W f g ->
    (forall u, a <= u <= b -> diff Z u (f u)) ->
    (forall u, a <= u <= b -> 0 <= Z u <= A u) ->
    (forall u, a <= u <= b -> f u <= 2*A u-D u-Q*Y u) ->
    forall t, a <= t -> t+2 <= b -> E (2*t-T/2) <= W t ->
    (forall v, t <= v <= b -> W v <= E (K*(v-t))*W t) ->
    0 <= Y t -> W t <= P*(D t+Y t) -> W t <= L0*A t.
Proof.
move=> k2 cn pp.
have hn : 0 <= H := mulr_ge0 (mulr_ge0 (ler0n R 5) cn)
  (ltW (real_exponential_positive laws _)).
have x0 := mulr_ge0 (mulr_ge0 (ler0n R 2) (ltW pp)) hn.
pose h := (2*P*H+1)^-1.
have cost : 0 < 2*P*H+1 by lra.
have hp : 0 < h by rewrite /h invr_gt0.
have h1 : h <= 1.
  by rewrite /h -[leRHS]invr1 (lef_pV2 cost ltr01); lra.
have pay : 2*P*H*h <= 1.
  by rewrite /h ler_pdivrMr //; lra.
pose B := 2*P*(1+2*h)/h.
have bp : 0 < B := divr_gt0 (mulr_gt0 (mulr_gt0 (ltr0n R 2) pp)
  (addr_gt0 ltr01 (mulr_gt0 (ltr0n R 2) hp))) hp.
exists (1+B); split; first by rewrite lerDl (ltW bp).
move=> a b T Q W A Z f g D Y tn q1 rate dz bank source t at0 room
  large growth yn scalar.
have wn := le_trans (ltW (real_exponential_positive laws _)) large.
have it : a <= t <= b by apply/andP; split; lra.
have iu : a <= t+h <= b by apply/andP; split; lra.
have [zn za] := andP (bank t it).
have an := le_trans zn za.
have raised : B*A t <= (1+B)*A t.
  by rewrite mulrDl mul1r lerDr.
apply: (le_trans _ raised).
apply: (@aer_excess_payment R t h (A t) (W t) (D t) (Y t) P H Q
  Z f hp pp hn q1 pay wn yn scalar za (andP (bank _ iu)).1).
- move=> u /andP[tu up]; apply: dz; apply/andP; split; lra.
move=> u /andP[tu up].
have inc := @aer_excess_controlled_increment R a b T K C W f g tn k2 cn
  rate t u (W t) at0 room large growth (ltac:(by apply/andP; split; lra)).
apply: (le_trans inc); rewrite lerD2r.
by have := source t it; lra.
Qed.
End ExcessGrowthPay.
