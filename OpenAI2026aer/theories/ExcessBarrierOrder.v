(** OpenAI (2026), Proposition 5.4. Lower supports for the comparison. *)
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


Section ExcessBarrierOrder.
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

(** Source for [aer_excess_offset_order]: blueprint eq:ex:barrier-derivative.
    The increment is increasing for both choices of the wells. *)
Lemma aer_excess_offset_order a r :
    0 < a -> a <= r -> p a <= p r.
Proof.
move=> ap le.
have rp := lt_le_trans ap le.
rewrite /aer_excess_offset; case: multi.
- exact (ler_wpM2r (ltac:(by rewrite invr_ge0 ler0n) : (0:R) <= 64^-1) le).
rewrite lerD2l lerN2 (lef_pV2 (exprn_gt0 2 rp) (exprn_gt0 2 ap)).
exact (lerXn2r 2 (ltW ap) (ltW rp) le).
Qed.

(** Source for [aer_excess_coefficient_order]: blueprint eq:ex:k-evolution.
    Above level one the reciprocal coefficient has
    Lipschitz constant one. *)
Lemma aer_excess_coefficient_order a r :
    1 <= a -> a <= r -> 0 <= B r-B a <= r-a.
Proof.
move=> a1 le.
have ap := lt_le_trans ltr01 a1.
have rp := lt_le_trans ap le.
have cap := mulr_ege1 a1 (le_trans a1 le).
have pos := mulr_gt0 ap rp.
have eqn : B r-B a = (r-a)/(a*r).
  rewrite /aer_excess_inverse_coefficient.
  by field; rewrite (gt_eqF ap) (gt_eqF rp).
rewrite eqn; apply/andP; split.
- exact (divr_ge0 (ltac:(by rewrite subr_ge0) : 0 <= r-a) (ltW pos)).
rewrite ler_pdivrMr //.
exact (ler_peMr (ltac:(by rewrite subr_ge0) : 0 <= r-a) cap).
Qed.

(** Source for [aer_excess_barrier_order]: blueprint
    eq:ex:barrier-derivative. A pointwise lower support g
    for the envelope I gives a lower support after the
    level is recomputed using g. *)
Theorem aer_excess_barrier_order t I Z U g :
    0 < g <= I -> 0 <= Z -> 1 <= 2*t-L I -> 1 <= B (2*t-L I) ->
    F (2*t-L g) g Z U <= F (2*t-L I) I Z U.
Proof.
move=> /andP[gp le] zn a1 big.
have ip := lt_le_trans gp le.
pose a := 2*t-L I.
pose r := 2*t-L g.
have ar : a <= r.
  by rewrite /a /r lerD2l lerN2 real_logarithm_order.
have step : (r-a)*g <= I-g.
  have low := ler_wpM2r (ltW gp) (real_exponential_tangent laws (L I-L g)).
  have eqn := real_exponential_add laws (L I-L g) (L g).
  rewrite subrK (real_exponential_logarithm laws gp)
    (real_exponential_logarithm laws ip) in eqn.
  have id0 : r-a = L I-L g by rewrite /a /r; ring.
  rewrite id0; rewrite -eqn mulrDl in low; lra.
have [first second] := andP (aer_excess_coefficient_order a1 ar).
have gap : (B r-B a)*(g-Z) <= I-g.
  apply: (le_trans _ step).
  apply: (le_trans _ (ler_wpM2r (ltW gp) second)).
  by apply: (ler_wpM2l first); rewrite lerBlDr lerDl.
have diff := ler_peMl (ltac:(by rewrite subr_ge0) : 0 <= I-g) big.
have offset := ler_wpM2r zn
  (aer_excess_offset_order (lt_le_trans ltr01 a1) ar).
have id0 : F r g Z U-F a I Z U =
    (B r-B a)*(g-Z)-B a*(I-g)-(p r*Z-p a*Z).
  by rewrite /aer_excess_barrier; ring.
rewrite -subr_le0 id0; lra.
Qed.
End ExcessBarrierOrder.
