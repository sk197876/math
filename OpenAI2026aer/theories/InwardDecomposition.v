(** OpenAI (2026), Lemma 8.1. Decomposition into angular and radial derivatives. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval lra ring realfun normedtype.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  NormRegularityLocal ProductInnerDifferential NormBoundedLinearTopology
  InnerMetric InnerNorm InnerCauchy InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound
  HomSpaceTopology NormClassZeroWhole EuclideanDistributionMeasureContext NormPowerScalar
  NormClassOneDirectionalField CoordinateClassSuccessor NormPartialDerivative
  RealMetricBackground RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives.
From Allard Require Import AllardHomInnerProduct.
From OpenAI2026aer Require Import BundleCut.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardDecomposition.
Variables (R : realType) (m : nat).
Local Notation V := (R_n R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation line := (real_line_metric R).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation H := (Hom V R^o).
Local Notation D := (@has_real_curve_derivative R).
Local Notation e := (@coordinate_basis R m).


(** Source for [aer_inward_fraction]: blueprint eq:in:radialfield.
    The coefficient multiplies the radius vector itself. *)
Definition aer_inward_fraction (x v : V) := B x v / N x^+2.

Local Notation a := aer_inward_fraction.

(** Source for [aer_inward_radius_lower]: blueprint eq:in:thinmass.
    On the wider collar the radius is at least half the chart
    radius. *)
Lemma aer_inward_radius_lower (r : R) (x : V) :
  0 < r -> r^+2 <= 2*N x^+2 -> 0 < N x /\ r <= 2*N x.
Proof.
move=> rp high.
have nn := inner_norm_nonnegative hB x.
rewrite !expr2 in high; split; nra.
Qed.

(** Source for [aer_inward_fraction_radial]: blueprint eq:in:radialfield.
    Passing to the unit radial vector multiplies the coefficient
    by the radius. *)
Lemma aer_inward_fraction_radial (x v : V) (w : R) :
  0 < N x -> B x v = N x*w -> a x v * N x = w.
Proof.
move=> xp value.
apply: (mulIf (lt0r_neq0 xp)).
by rewrite -(mulrA (a x v) (N x) (N x)) -[N x*N x]expr2 /aer_inward_fraction
  divfK ?gt_eqF ?exprn_gt0 // value mulrC.
Qed.

(** Source for [aer_inward_transverse]: blueprint eq:in:radialfield.
    The component orthogonal to the radius has norm at most
    that of the initial vector. *)
Lemma aer_inward_transverse (r : R) (x v : V) :
  0 < r -> r^+2 <= 2*N x^+2 ->
  [ /\ B x (v-a x v*:x) = 0, N (v-a x v*:x) <= N v &
    `|a x v| <= 2/r*N v ].
Proof.
move=> rp high.
have [xp low] := aer_inward_radius_lower rp high.
have square := exprn_gt0 2 xp.
have pair : a x v * N x^+2 = B x v by rewrite /aer_inward_fraction divfK ?gt_eqF.
pose w := v-a x v*:x.
have orth : B x w = 0.
  by rewrite /w (bilBr (inner_bilinear hB)) (inner_scaler hB) -(inner_norm_sqr hB) pair subrr.
split=> //.
- have same : B v w = N w^+2.
    rewrite inner_norm_sqr [in RHS]/w (bilBl (inner_bilinear hB)) (inner_scalel hB).
    by rewrite orth mulr0 subr0.
  have le := inner_cauchy hB v w.
  rewrite same (ger0_norm (sqr_ge0 _)) expr2 in le.
  have wn := inner_norm_nonnegative hB w.
  have vn := inner_norm_nonnegative hB v.
  change (is_true (N w <= N v)); nra.
have cs := inner_cauchy hB x v.
rewrite -pair normrM (ger0_norm (sqr_ge0 _)) expr2 mulrA [N x * N v]mulrC in cs.
have val : `|a x v|*N x <= N v by rewrite -(ler_pM2r xp).
have le := ler_wpM2l (normr_ge0 (a x v)) low.
rewrite mulrCA in le.
have final := le_trans le (ler_wpM2l (ler0n R 2) val).
by rewrite (mulrAC 2) ler_pdivlMr.
Qed.

(** Source for [aer_inward_scalar_gradient]: blueprint eq:in:radialfield.
    Split the derivative into the angular part and the radial
    part. The radial part differs from the source by the sum of
    the cutoff error and a multiple of the primitive itself. *)
Theorem aer_inward_scalar_gradient (x v : V) (P : H) (r c F g W K J T : R) :
  0 < r -> r^+2 <= 2*N x^+2 -> 0 <= c ->
  `|F| <= K*W -> `|c*F + P x - g| <= J*W ->
  (forall u, B x u = 0 -> `|P u| <= T*W/r*N u) ->
  0 <= T -> 0 <= W ->
  `|P v - a x v*g| <= (T + 2*(J+c*K))*W/r*N v.
Proof.
move=> rp high cn value err orth tn wn.
have [perp short frac] := @aer_inward_transverse r x v rp high.
pose w := v-a x v*:x.
have radial : `|P x - g| <= (J+c*K)*W.
  have eqn : P x - g = (c*F+P x-g) + -(c*F) by ring.
  rewrite eqn; apply: (le_trans (ler_normD _ _)).
  rewrite normrN normrM (ger0_norm cn) mulrDl -mulrA.
  exact (lerD err (ler_wpM2l cn value)).
have ang := le_trans (orth w perp) (ler_wpM2l (divr_ge0 (mulr_ge0 tn wn) (ltW rp)) short).
have eqn : P v - a x v*g = P w + a x v*(P x-g).
  rewrite /w (linB (hom_linear _)) (linZ (hom_linear _)).
  change (P v-a x v*g = P v-a x v*P x+a x v*(P x-g)); ring.
rewrite eqn; apply: (le_trans (ler_normD _ _)).
rewrite normrM; apply: (le_trans (lerD ang (ler_pM (normr_ge0 _) (normr_ge0 _) frac radial))).
have eq : T*W/r*N v + 2/r*N v*((J+c*K)*W) = (T+2*(J+c*K))*W/r*N v by ring.
by rewrite eq.
Qed.
End InwardDecomposition.
