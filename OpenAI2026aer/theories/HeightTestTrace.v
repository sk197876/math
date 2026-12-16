(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The upper bound for the trace in the height identity. *)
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
From Federer Require Import TensorUP HomSpaceTopology HomNormBound
  EuclideanHomOperator HomOperatorNorm HomInnerTrace HomInnerCoordinates
  TraceDefinition TraceCyclic OrthonormalFamilies.
From OpenAI2026aer Require Import TiltSpectrum TiltBlock.
From OpenAI2026aer Require Import HeightQuotient HeightTraceError HeightVectorBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightTestTrace.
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
Local Notation basis := (@coordinate_basisP R n).
Local Notation hIP := (hom_inner_productP hB hB basis).
Local Notation ON := (@euclidean_operator_norm R n n).

(** Source for [aer_height_test_trace]: blueprint in:frequency,
    after eq:in:heightidentity. Estimate the radial flux directly
    by the length of the half gradient when removing the
    denominator. *)
Theorem aer_height_test_trace (S T : G) (Y : Hom E E)
    (W z : E) (t r K C D eps : R) :
  0 <= t -> 0 <= r -> 0 <= K -> 0 <= C -> 0 <= D -> 0 < eps ->
  P S W = W -> ON (Y-P S) <= C*r ->
  N z <= r -> N W <= 2*r -> N z <= 2*D*N W ->
  t <= 4*(N W)^+2 -> `|t-(N W)^+2| <= K*N z*(N W)^+2 ->
  let a := t/((N W)^+2+eps) in
  (N z)^+2*(a*IP Y (P T)+
    (2*B W (P T W)-a*(2*B W (Y (P T W))))/((N W)^+2+eps))+
     2*a*B z (P T W) <=
    (m%:R+((m%:R+6)*K+(4 * m%:R+8)*C)*r)*(N z)^+2+2*B z (P T W)+
    (4*(m%:R+2)*D^+2+4*D)*eps.
Proof.
move=> t0 r0 k0 c0 d0 ep tang small zr wr zw tq near.
have [first second] := aer_height_vector_error T tang small.
have [fr fd] := aer_height_vector_flux T wr zw.
have bound := aer_plane_trace_upper T small.
have z0 := inner_norm_nonnegative hB z.
have zq : (N z)^+2 <= 4*D^+2*(N W)^+2.
  have := lerXn2r 2 z0 (le_trans z0 zw) zw.
  by rewrite !exprMn -[2^+2]natrX.
exact: (aer_height_trace_error (ler0n R m) (sqr_ge0 _) t0 z0 k0 c0 d0
  r0 ep zr zq tq near first second bound fr fd).
Qed.
End HeightTestTrace.
