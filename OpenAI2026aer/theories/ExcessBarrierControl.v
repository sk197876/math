(** OpenAI (2026), Proposition 5.4. Bounds for the coefficients. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives RealMetricBackground
  RealDerivativeContinuity CompactMaximum CompactRelativeMaximum.

From Federer Require Import ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import RadialDifferentiation InwardBarrier ExcessSupport
  ContactPotential GaussianDifferentiation ExcessBarrier.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessBarrierControl.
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
Variables (a C : R).
Local Notation y := ((a^+2)^-1).
Local Notation d := (y+q a).
Local Notation w := ((B a)^-1).

(** Source for [aer_excess_barrier_coefficient]: blueprint
    eq:ex:k-evolution. A single lower bound on the constant
    b controls the moment coefficient during the whole stage,
    even when the path returns to smaller levels. *)
Theorem aer_excess_barrier_coefficient :
    0 <= C -> 1 <= a -> 32*(C+1) <= b ->
    [ /\ 16 <= B a, 0 <= w <= 1/8, B a*w = 1, C*(4*w) <= 1/4 &
      b-1 <= B a <= b ].
Proof.
move=> cn a1 big.
have ap := lt_le_trans ltr01 a1.
have cost : a^-1 <= 1 by rewrite invf_le1.
have an : 0 <= a^-1 by rewrite invr_ge0 ltW.
have full : b-1 <= B a <= b.
  by rewrite /aer_excess_inverse_coefficient; apply/andP; split; lra.
have first : 16 <= B a by have [left _] := andP full; rewrite mulrDr mulr1 in big; lra.
have paid : 16*C <= B a by have [left _] := andP full; rewrite mulrDr mulr1 in big; lra.
have bp := lt_le_trans (ltr0n R 16) first.
split=> //.
- apply/andP; split; first by rewrite invr_ge0 ltW.
  rewrite mul1r (lef_pV2 bp (ltr0n R 8)); lra.
- by rewrite divff ?lt0r_neq0.
rewrite mulrA ler_pdivrMr //.
lra.
Qed.

(** Source for [aer_excess_barrier_offset]: blueprint
    eq:ex:barrier-derivative and eq:ex:reset-algebra. The
    bound involving C is needed only for a single well. *)
Theorem aer_excess_barrier_offset :
    0 <= C -> 32*(C+1) <= a ->
    [ /\ 0 < y <= 1/8, 0 <= d <= 1/8, -3 <= p a &
      multi = false -> C*d <= 1/4 ].
Proof.
move=> cn low; rewrite mulrDr mulr1 in low.
have a1 : 1 <= a by lra.
have ap := lt_le_trans ltr01 a1.
have high := ler_peMr (ltW ap) a1.
rewrite -expr2 in high.
have pp := exprn_gt0 2 ap.
have yn := ltW (ltac:(by rewrite invr_gt0) : 0 < y).
have y1 : y <= 1/32 by rewrite mul1r (lef_pV2 pp (ltr0n R 32)); lra.
have cy : C*y <= 1/32.
  rewrite ler_pdivrMr //; lra.
have pn := divr_ge0 (mulr_ge0 (ler0n R 2) yn) (ltW ap).
have cap : 2*y/a <= 2*y.
  rewrite ler_pdivrMr //.
  exact (ler_peMr (mulr_ge0 (ler0n R 2) yn) a1).
rewrite /aer_excess_offset /aer_excess_offset_rate.
case: multi; split.
- by apply/andP; split; [rewrite invr_gt0|lra].
- by apply/andP; split; lra.
- lra.
- by [].
- by apply/andP; split; [rewrite invr_gt0|lra].
- by apply/andP; split; lra.
- lra.
move=> _.
have step := ler_wpM2l cn cap.
by rewrite [C*(2*y)]mulrCA in step; rewrite mulrDr; lra.
Qed.

(** Source for [aer_excess_barrier_accuracy]: blueprint
    eq:ex:transition. Four inverse powers suffice for
    the strict comparison. *)
Theorem aer_excess_barrier_accuracy (P : nat) I :
    32 <= a -> (4 <= P)%N -> 0 <= I ->
    a*((a^+P)^-1*I) <= y*I/32.
Proof.
move=> a0 high ip.
have a1 : 1 <= a by lra.
have ap := lt_le_trans ltr01 a1.
have pos := exprn_gt0 P ap.
have cap : a^+3*32 <= a^+P.
  apply: (le_trans _ (ler_weXn2l a1 high)).
  by rewrite [a^+4]exprSr; exact (ler_wpM2l (ltW (exprn_gt0 3 ap)) a0).
rewrite mulrA [y*I/32]mulrAC.
apply: (ler_wpM2r ip).
have gp := mulr_gt0 (exprn_gt0 3 ap) (ltr0n R 32).
have le : (a^+P)^-1 <= (a^+3*32)^-1 by rewrite (lef_pV2 pos gp).
apply: (le_trans (ler_wpM2l (ltW ap) le)).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; field; rewrite gt_eqF.
Qed.

(** Source for [aer_excess_barrier_minorant]: blueprint
    eq:ex:comparison. Before the comparison has fallen by I,
    one extra unit in the reciprocal coefficient suffices. *)
Lemma aer_excess_barrier_minorant I Z U :
    0 <= Z -> 16 <= B a -> -3 <= p a ->
    -I <= F a I Z U -> U <= (B a+1)*I.
Proof.
move=> zn big low.
have ge := mulr_ge0 (ltac:(by lra) : 0 <= B a+p a) zn.
rewrite /aer_excess_barrier [B a*(I-Z)]mulrBr [(B a+1)*I]mulrDl mul1r.
by rewrite mulrDl in ge; lra.
Qed.
End ExcessBarrierControl.
