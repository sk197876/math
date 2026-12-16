(** OpenAI (2026), Section 5.3.
    Combining the half-gradients of two squared distances. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import Hom Bilinear InnerMetric InnerNorm InnerNormInequalities
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws InnerCauchy RealNormUP RealMetricBackground
  NormDifferentialUP NormHigherCurveDerivativeUP NormClassOneUP NormRegularity NormRegularityOperations
  NormDifferentialLinear NormDifferentialArithmetic NormDifferentialDirectional
  NormDifferentialBilinearProduct NormRegularityBilinear NormBoundedBilinearUP
  NormDifferentialScalarProduct NormBoundedLinearTopology ProductInnerDifferential
  ContinuousMultilinearUP ContinuousMultilinearSealed NormClassHigherScalarQuotient
  ScalarCoefficients RealCurveDerivativeUP RealCurvePolynomialDerivatives.

From OpenAI2026aer Require Import HeightCalculus ExcessMix.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessMixVector.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation H := (Hom E R^o).
Local Notation T := (Hom E E).
Local Notation mix := (@aer_excess_mix R).
Variables (a b : R) (x y : E).
Local Notation u := (a/(a+b)).
Local Notation v := (b/(a+b)).
Local Notation M := (mix a b).

(** Source for [aer_excess_mix_vector]: blueprint eq:ex:multiplier-bounds.
    This is half the gradient of the new scalar. *)
Definition aer_excess_mix_vector := v^+2 *: x + u^+2 *: y.

(** Source for [aer_excess_mix_difference]: blueprint ex:new-multipliers. *)
Definition aer_excess_mix_difference := v *: x - u *: y.

Local Notation Z := aer_excess_mix_difference.
Hypotheses (an : 0 <= a) (bn : 0 <= b) (pos : 0 < a+b)
  (ax : N x^+2 <= a) (by0 : N y^+2 <= b).

Local Lemma excess_mix_major :
    v^+2*N x^+2 + u^+2*N y^+2 <= M.
Proof.
rewrite -(@aer_excess_mix_square R a b an bn pos).
exact (lerD (ler_wpM2l (sqr_ge0 _) ax) (ler_wpM2l (sqr_ge0 _) by0)).
Qed.

(** Source for [aer_excess_mix_vector_square]: blueprint
    eq:ex:multiplier-bounds. The constant in front
    of the new scalar is one. *)
Theorem aer_excess_mix_vector_square : N aer_excess_mix_vector^+2 <= M.
Proof.
have [/andP[un _] /andP[vn _] sum _ _] := @aer_excess_mix_pair R a b an bn pos.
have tri := inner_norm_triangle hB (v^+2 *: x) (u^+2 *: y).
rewrite !inner_normZ !(ger0_norm (sqr_ge0 _)) in tri.
have sq := lerXn2r 2 (inner_norm_nonnegative hB _) (le_trans
  (inner_norm_nonnegative hB _) tri) tri.
apply: (le_trans sq); apply: (le_trans _ excess_mix_major).
have hi : v^+2+u^+2 <= 1.
  by have := mulr_ge0 un vn; have h := congr1 (fun t => t^+2) sum; nra.
have step := ler_piMr (addr_ge0 (mulr_ge0 (sqr_ge0 (v)) (sqr_ge0 (N x)))
  (mulr_ge0 (sqr_ge0 (u)) (sqr_ge0 (N y)))) hi.
apply: (le_trans _ step).
by have := sqr_ge0 (u*v*(N x-N y)); nra.
Qed.

(** Source for [aer_excess_mix_difference_square]: blueprint
    eq:ex:multiplier-bounds. This controls the rank-one
    correction in the derivative. *)
Lemma aer_excess_mix_difference_square : N Z^+2 <= 2*M.
Proof.
have [/andP[un _] /andP[vn _] _ _ _] := @aer_excess_mix_pair R a b an bn pos.
have tri := inner_norm_triangle hB (v *: x) (- (u *: y)).
rewrite inner_normN !inner_normZ (ger0_norm vn) (ger0_norm un) in tri.
apply: (le_trans (lerXn2r 2 (inner_norm_nonnegative hB _) (le_trans
  (inner_norm_nonnegative hB _) tri) tri)).
apply: (le_trans _ (ler_wpM2l (ler0n R 2) excess_mix_major)).
by have := sqr_ge0 (v*N x-u*N y); nra.
Qed.

(** Source for [aer_excess_mix_correction]: blueprint
    eq:ex:multiplier-bounds. The derivative cost
    vanishes when either squared distance vanishes. *)
Theorem aer_excess_mix_correction (w : E) :
    N ((4/(a+b)*B Z w) *: Z) <= 8*(u*v)*N w.
Proof.
have nz := inner_norm_nonnegative hB Z.
have nw := inner_norm_nonnegative hB w.
have kn := divr_ge0 (ler0n R 4) (ltW pos).
rewrite inner_normZ normrM (ger0_norm kn).
apply: (le_trans (ler_wpM2r nz (ler_wpM2l kn (inner_cauchy hB Z w)))).
have eqn : 4/(a+b)*(N Z*N w)*N Z = 4/(a+b)*(N Z^+2)*N w by ring.
rewrite eqn.
apply: (ler_wpM2r nw).
apply: (le_trans (ler_wpM2l kn aer_excess_mix_difference_square)).
rewrite (@aer_excess_mix_scale R a b pos).
have id : 4/(a+b)*(2*(u*v*(a+b))) = 8*(u*v)*((a+b)^-1*(a+b)) by ring.
by rewrite id (mulVf (lt0r_neq0 pos)) mulr1.
Qed.
End ExcessMixVector.
