(** OpenAI (2026), Lemma 6.1. The signs at a reset and away from a reset. *)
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

Section WitnessSigns.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation diff := (@has_real_curve_derivative R).

(** Source for [aer_witness_free_sign]: blueprint pk:witnesses,
    eq:ex:derivatives. Off the contact set the envelope
    increases faster than the error term. *)
Lemma aer_witness_free_sign (I z w b K : R) :
    0 < I -> 0 <= w -> 0 <= b -> 4 <= K -> z <= 2* b* I ->
    z+2* b* I <= (w+b)*(K* I).
Proof.
move=> ip wn bn k4 top.
have lk : 4* b <= (w+b)* K.
  by have := ler_wpM2l (addr_ge0 wn bn) k4; nra.
by have := ler_wpM2r (ltW ip) lk; nra.
Qed.

(** Source for [aer_witness_one_sign]: blueprint pk:witnesses,
    eq:pk:single-witness. Use the horizontal lower bound
    at a reset. *)
Lemma aer_witness_one_sign (I z w d : R) :
    0 < I -> 0 <= w -> z <= -8* I -> I <= d ->
    z+2*1* I <= (w+1)* d.
Proof.
move=> ip wn low high.
by have := mulr_ge0 wn (le_trans (ltW ip) high); nra.
Qed.

(** Source for [aer_witness_many_sign]: blueprint pk:witnesses,
    eq:pk:source-transition. At a reset where the source
    decreases, the comparison uses the bound on the ratio
    and the order of the two derivatives. *)
Lemma aer_witness_many_sign (I z w b d : R) :
    0 < I -> 0 <= w <= 1/2 -> 0 <= b <= 1/8 ->
    z <= -(8* b)* I -> z <= d ->
    z+2* b* I <= (w+b)* d.
Proof.
move=> ip /andP[wn wh] /andP[bn bh] low le.
have small : w+b <= 3/4 by lra.
have step := ler_wpM2l (addr_ge0 wn bn) le.
have hn := mulr_ge0 bn (ltW ip).
have zn : 0 <= -z by nra.
by have := ler_wpM2r zn small; nra.
Qed.

(** Source for [aer_witness_band_error]: blueprint
    eq:pk:weighted-scalar. The power can be reduced
    to one on the traversal. *)
Lemma aer_witness_band_error (P : nat) (B x I : R) :
    (2 <= P)%N -> 16 <= B -> B <= x -> 0 < I ->
    (x^+P)^-1* I <= I/B /\ I/B <= I/8.
Proof.
move=> power size lo ip.
have bp : 0 < B by lra.
have xp := lt_le_trans bp lo.
have pn : (1 <= P)%N := leq_trans (leqnn 1) (leq_trans (leqnSn 1) power).
have x1 : 1 <= x by lra.
have xb := ler_weXn2l x1 pn.
rewrite expr1 in xb.
split.
- by rewrite mulrC (ler_pM2l ip) (lef_pV2 (exprn_gt0 P xp) bp); exact (le_trans lo xb).
by rewrite (ler_pM2l ip) (lef_pV2 bp (ltr0n R 8)); lra.
Qed.
End WitnessSigns.
