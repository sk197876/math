(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The half gradient of the squared radius in the height test. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightVectorBounds.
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

(** Source for [aer_projected_length]: Allard 2.3(2), p. 422.
    Auxiliary estimate for eq:in:heightidentity. *)
Lemma aer_projected_length (T : G) (w : E) : N (P T w) <= N w.
Proof.
have square := allard_2_3_2 (projection_grassmannP T) w.
have cauchy := inner_cauchy_upper hB (P T w) w.
have positive := inner_norm_nonnegative hB (P T w).
have nonnegative := inner_norm_nonnegative hB w.
rewrite -square in cauchy; nra.
Qed.

(** Source for [aer_plane_trace_upper]: blueprint in:frequency,
    after eq:in:heightidentity. Take the trace in an orthonormal
    basis of T. *)
Lemma aer_plane_trace_upper (S T : G) (Y : Hom E E) (d : R) :
  ON (Y-P S) <= d -> IP Y (P T) <= m%:R+m%:R*d.
Proof.
move=> small.
have main := (andP (aer_tilt_trace_square S T).1).1.
rewrite aer_tilt_complement subr_ge0 in main.
rewrite -(subrK (IP (P S) (P T)) (IP Y (P T))) addrC.
apply: lerD main _.
have [u [b [orth frame _ _ _]]] := aer_tilt_eigenframe T T.
rewrite -(bilBl (inner_bilinear hIP)) frame frame_projector_hom_inner.
have many : \sum_(i < m) d = m%:R*d by rewrite sumr_const card_ord mulr_natl.
rewrite -many; apply: ler_sum=> i _.
have unit : N (u i) = 1.
  by apply: inner_norm_value; [exact: ler01 | rewrite orth eqxx /= expr1n].
have le := hom_operator_norm_bound hB hB basis (Y-P S) (u i).
have cs := inner_cauchy_upper hB ((Y-P S) (u i)) (u i).
rewrite unit !mulr1 in le cs.
exact: (le_trans cs (le_trans le small)).
Qed.
(** Source for [aer_height_vector_error]: blueprint in:frequency,
    after eq:in:heightidentity. The half gradient W is tangent
    to S, so only the difference of Y and S contributes. *)
Lemma aer_height_vector_error (S T : G) (Y : Hom E E) (W : E) (d : R) :
  P S W = W -> ON (Y-P S) <= d ->
  `|B W (P T W)| <= (N W)^+2 /\
  `|B W (P T W)-B W (Y (P T W))| <= d*(N W)^+2.
Proof.
move=> tang small.
have high := aer_projected_length T W.
have w0 := inner_norm_nonnegative hB W.
split.
- apply: (le_trans (inner_cauchy hB W (P T W))).
  by rewrite expr2 ler_wpM2l.
have diff : B W ((Y-P S) (P T W)) = B W (Y (P T W))-B W (P T W).
  rewrite (linB (hom_eval_linear _)) (bilBr (inner_bilinear hB)).
  by rewrite -(orthogonal_projector_symmetric (projection_grassmannP S) W) tang.
rewrite -opprB normrN -diff.
apply: (le_trans (inner_cauchy hB _ _)).
have le := hom_operator_norm_bound hB hB basis (Y-P S) (P T W).
have bound := ler_pM (hom_operator_norm_nonnegative _ _ _ _)
  (inner_norm_nonnegative hB _) small high.
rewrite expr2 mulrA mulrC.
exact: (ler_wpM2r w0 (le_trans le bound)).
Qed.

(** Source for [aer_height_vector_flux]: blueprint in:frequency,
    after eq:in:heightidentity. The second bound is used only
    for the error due to regularisation. *)
Lemma aer_height_vector_flux (T : G) (W z : E) (r D : R) :
  N W <= 2*r -> N z <= 2*D*N W ->
  `|B z (P T W)| <= 2*r*N z /\ `|B z (P T W)| <= 2*D*(N W)^+2.
Proof.
move=> wr zw.
have bound := le_trans (inner_cauchy hB z (P T W))
  (ler_wpM2l (inner_norm_nonnegative hB z) (aer_projected_length T W)).
split; apply: (le_trans bound).
- by rewrite mulrC ler_wpM2r ?inner_norm_nonnegative.
by rewrite expr2 mulrA ler_wpM2r ?inner_norm_nonnegative.
Qed.
End HeightVectorBounds.
