(** OpenAI (2026), Proposition 5.4. The comparison at a fixed level. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From Federer Require Import ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import RadialDifferentiation InwardBarrier ExcessSupport
  ContactPotential GaussianDifferentiation ExcessBarrier ExcessBarrierControl
  ExcessBarrierLaw.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessBarrierDrift.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).
Variables (multi : bool) (b : R).
Local Notation p := (@aer_excess_offset R multi).
Local Notation q := (@aer_excess_offset_rate R multi).
Local Notation B := (@aer_excess_inverse_coefficient R b).
Local Notation F := (@aer_excess_barrier R multi b).
Variables (P : nat) (a C K G I Z D H Y U R0 dI f dU : R).
Local Notation err := ((a^+P)^-1*I).
Local Notation price := (10*H+err).
Local Notation w := ((B a)^-1).
Local Notation y := ((a^+2)^-1).
Local Notation d := (y+q a).
Local Notation h := ((d*Z-y*I)/I).

(** Source for [aer_excess_barrier_drift]: blueprint
    eq:ex:moment-derivative, eq:ex:radial-bound and
    eq:ex:barrier-derivative. The threshold on the level
    is imposed after the uniform derivative bound C and
    before the choice of a particular stage. *)
Theorem aer_excess_barrier_drift :
    (4 <= P)%N -> 10 <= K -> 0 <= C ->
    32*(C+1) <= b -> 32*(C+1) <= a ->
    0 < I -> 0 <= Z <= I -> 0 <= Y -> 0 <= H <= D ->
    F a I Z U = 0 -> `|f| <= C*I -> f+D <= 2*I ->
    dU <= 2*D+price -> 4*w*D <= R0+4*w^+2*U+2*w*price ->
    (f+Y+R0 <= dI /\ 2*I-err <= D+Y+f) \/ dI = K*I ->
    (multi = false -> H = 0) ->
    (multi -> 0 <= G /\ 40 <= a/64*G /\ f+G*H <= err) ->
    0 < (B a+h)*dI-2*h*I-dU-(B a+p a)*f.
Proof.
move=> p4 large cn big low ip zs yn hd eqn rate src up radial slope single several.
have a0 : 32 <= a by rewrite mulrDr mulr1 in low; have := mulr_ge0 (ler0n R 32) cn; lra.
have a1 := le_trans (ltac:(by rewrite ler1n) : (1:R) <= 32) a0.
have a4 := le_trans (ltac:(by rewrite ler_nat) : (4:R) <= 32) a0.
have [first ww inv cw _] := @aer_excess_barrier_coefficient R b a C cn a1 big.
have [qs ds _ cd] := @aer_excess_barrier_offset R multi a C cn low.
have paid := @aer_excess_barrier_accuracy R a P I a0 p4 (ltW ip).
have en : 0 <= err.
  by apply: (mulr_ge0 _ (ltW ip)); rewrite invr_ge0; exact (exprn_ge0 _ (le_trans ler01 a1)).
have id0 : w*U = I-(1+w* p a)*Z.
  have aux : U = B a*(I-Z)-p a*Z by rewrite /aer_excess_barrier in eqn; lra.
  by rewrite aux mulrBr [w*(_*(I-Z))]mulrA [w*B a]mulrC inv; ring.
have hh : h*I = d*Z-y*I by rewrite divfK ?gt_eqF.
apply: (@aer_excess_barrier_law R I D H U Z f Y R0 dI dU err (B a)
  w (p a) h y d a C G K ip zs hd yn en paid first ww inv a4 qs ds large
  hh id0 src up radial slope).
case flag: multi.
- right; split; first by rewrite /aer_excess_offset.
  by apply: several.
left; split; first by rewrite /aer_excess_offset.
split; first exact (single flag).
split; first exact cn.
split; first by move: cd; rewrite flag=> step; exact (step erefl).
by split.
Qed.
End ExcessBarrierDrift.
