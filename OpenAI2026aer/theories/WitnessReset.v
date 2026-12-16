(** OpenAI (2026), Lemma 6.1. Consequences of the scalar and transition estimates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From Federer Require Import ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import RadialDifferentiation InwardBarrier ExcessPath
  ExcessSupport ExcessComparison.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WitnessReset.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

(** Source for [aer_witness_defect]: blueprint eq:pk:weighted-scalar
    and eq:pk:regular-path. At a reset where the tilt is
    small, the scalar estimate gives a lower bound for
    the reference charge. *)
Lemma aer_witness_defect (I D Y C Q e z d : R) :
    0 < I -> 0 <= D -> 0 <= Y -> 1 <= C -> 20* C <= Q ->
    e <= I/8 -> I <= C*(D+Y)+e ->
    z <= 2* I-D-Q* Y -> 2* I-D-I/4 <= d ->
    D <= (10* C)^-1* I ->
    z <= -8* I /\ I <= d.
Proof.
move=> ip dn yn c1 large err scalar source horiz tiny.
have cp : 0 < 10* C by lra.
rewrite mulrC ler_pdivlMr // in tiny.
have cd := ler_wpM2r dn c1.
rewrite mul1r in cd.
have charge : I/2 <= C* Y by nra.
have payment := ler_wpM2r yn large.
by rewrite -mulrA in payment; split; nra.
Qed.

(** Source for [aer_witness_transition]: blueprint
    eq:pk:source-transition. The coefficient of the
    level in the comparison is [128/B]. A fixed lower
    bound for the logarithm suffices. *)
Lemma aer_witness_transition (x B c theta I H z e : R) :
    16 <= B -> B <= x <= 2* B -> 0 < c -> 0 < theta ->
    2050 <= c*(L B)^+2* theta -> 0 < I ->
    e <= I/B -> z+c*((L x)^+2/x)* H <= e ->
    theta* I <= H -> z <= -(8*(128/B))* I.
Proof.
move=> size /andP[lo hi] cp tp large ip err source loss.
have bp : 0 < B by lra.
have xp := lt_le_trans bp lo.
have pos : 0 <= L B by rewrite -real_logarithm_one real_logarithm_order ?ltr01 //; lra.
have le : L B <= L x by rewrite real_logarithm_order.
have sq := lerXn2r 2 pos (le_trans pos le) le.
have high := le_trans large (ler_wpM2r (ltW tp) (ler_wpM2l (ltW cp) sq)).
have bound : 1025/B <= c*((L x)^+2/x)* theta.
  have same : c*((L x)^+2/x)* theta = (c*(L x)^+2* theta)/x by ring.
  rewrite same ler_pdivlMr // mulrAC ler_pdivrMr //.
  apply: le_trans (ler_wpM2l (ler0n R 1025) hi) _.
  by rewrite mulrA -natrM; exact (ler_wpM2r (ltW bp) high).
have pay := ler_wpM2r (ltW ip) bound.
have value : c*((L x)^+2/x)* theta* I = c*((L x)^+2/x)*(theta* I) by ring.
rewrite value in pay.
have pn := mulr_ge0 (ltW cp) (divr_ge0 (sqr_ge0 (L x)) (ltW xp)).
have total := le_trans pay (ler_wpM2l pn loss).
have price : -(8*(128/B))* I = I/B-1025/B* I by ring.
rewrite price lerBrDr.
exact (le_trans (lerD (lexx z) total) (le_trans source err)).
Qed.
End WitnessReset.
