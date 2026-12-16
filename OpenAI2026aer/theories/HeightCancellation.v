(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The differentiated weight in the regularised height test. *)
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
From Federer Require Import HomInner FiniteCoordinates.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardOrthogonalProjectors AllardFirstVariation AllardFirstVariationScalarProduct.
From OpenAI2026aer Require Import HeightCalculus RadialProjection.
From OpenAI2026aer Require Import HeightProduct.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightCancellation.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation coef := (@scalar_coefficient_linear_map R R^o).
Local Notation H := (Hom E R^o).
Variable m : nat.
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).
Local Notation G := (projection_grassmann R n m).
Local Notation P T := (set_val (T : G) : Hom E E).

(** Source for [aer_height_cancellation]: blueprint in:frequency,
    eq:in:heightidentity. The factor that tends to one away
    from the central fibre is q divided by q plus eps. *)
Lemma aer_height_cancellation (rho t : E -> R) (v z : E -> E)
    (eps : R) x (T : G) :
  t x = (rho x)^+2 ->
  let W := fun x => rho x *: v x in
  let q := (N (W x))^+2 in
  rho x * B (aer_height_test W t eps z x) (P T (v x)) =
    t x * (N (z x))^+2 * aer_radial_factor T (v x) * (q / (q+eps)).
Proof.
move=> sq W q.
have same : q = t x * (N (v x))^+2.
  by rewrite /q /W inner_normZ exprMn -normrX (ger0_norm (sqr_ge0 _)) sq.
rewrite /aer_height_test /aer_height_vector !(inner_scalel hB).
rewrite (inner_symmetric hB (v x)) aer_radial_projection_identity.
by fold q; rewrite same sq; ring.
Qed.

(** Source for [aer_cancellation_remainder]: blueprint in:frequency,
    the cutoff argument following eq:in:heightidentity. The
    estimate is uniform up to the central fibre. *)
Lemma aer_cancellation_remainder (t q h z eps : R) :
  0 <= t -> t <= 4*q -> 0 <= q -> 0 <= h <= 1 -> 0 <= z -> 0 < eps ->
  t*z*h <= t*z*h*(q/(q+eps))+4*eps*z.
Proof.
move=> t0 bound q0 /andP[h0 h1] z0 ep.
have den : 0 < q+eps by lra.
have step : t*h <= 4*(q+eps).
  apply: (le_trans _ (le_trans bound _)).
  - by rewrite -[leRHS]mulr1 ler_wpM2l.
  by rewrite ler_wpM2l ?ler0n // lerDl ltW.
have val := ler_wpM2l (mulr_ge0 (ltW ep) z0) step.
rewrite -(ler_pM2r den) mulrDl -[t*z*h * _ * _]mulrA divfK ?gt_eqF //.
by nra.
Qed.
End HeightCancellation.
