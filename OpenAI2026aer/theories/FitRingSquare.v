(** OpenAI (2026), Lemma 7.1. The square of the weight in the energy estimate *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import Bilinear Hom RealNormUP NormDifferentialUP NormHigherCurveDerivativeUP
  NormDifferentialLinear NormDifferentialLocal NormDifferentialDirectional
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialArithmetic
  ContinuousMultilinearUP ContinuousMultilinearSealed ScalarUnitCutoffUP
  ScalarUnitCutoffSealed ScalarUnitCutoffSmooth ScalarClassZeroMeasurable
  RealCurveDerivativeUP RealCurveDerivativeLaws RealCurvePolynomialDerivatives
  RealCurveDerivativeAlgebra RealMetricBackground NormMetric NormMetricScaleContinuity
  RealOpenIntervals NormDifferentialLocalMaximum ScalarCoefficients.
From Allard Require Import AllardRadialScalarRegularity AllardSliceProfile.
From OpenAI2026aer Require Import InwardCalculus.

From Federer Require Import TensorUP ProductInnerDifferential NormBilinearDifferentialAlgebra Hom InnerMetric InnerNorm InnerNormInequalities
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws NormDifferentialBilinearProduct
  NormDifferentialSubtraction NormDifferentialFiniteCalculus
  NormRegularityBilinear NormBoundedBilinearUP NormDifferentialScalarProduct
  NormDifferentialLocal
  NormBoundedLinearTopology MetricClosedBalls CoveringFamilyUP EuclideanClosedBallCompact.
From Federer Require Import NormOperatorNorm.
From Allard Require Import AllardRadialSmoothLocalisation.
From OpenAI2026aer Require Import FitRingWeight.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitRingSquare.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation E := (R_n R m).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GN := (inner_norm_real_norm IP).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation field := (E -> R).
Local Notation derivative := (E -> Hom E R^o).
Local Notation C1 f := (@norm_class R E R^o N abs GN GA setT f 1%N).
Local Notation D := (@has_norm_differential R E R^o N abs setT).
Variable rho : R.


(** Source for [aer_fit_ring_test]: blueprint eq:ce:moment.
    The gap between the annuli leaves room for both the
    energy variation and the tests of the projected
    equations. *)
Record aer_fit_ring_test (chi c : field) (dc : derivative) (K : R) : Prop := {
  aer_fit_ring_one : forall x, N x <= 114*rho \/ 122*rho <= N x -> c x = 1;
  aer_fit_ring_zero : forall x, 116*rho <= N x <= 120*rho -> c x = 0 /\ dc x = 0;
  aer_fit_ring_range : forall x, 0 <= chi x <= 1;
  aer_fit_ring_square : forall x, c x = (chi x)^+2;
  aer_fit_ring_class : C1 c;
  aer_fit_ring_derivative : forall x, D c x (dc x);
  aer_fit_ring_constant : 0 <= K;
  aer_fit_ring_price : forall x h, `|dc x h| <= 2*chi x*K*N h
}.

(** Source for [aer_fit_ring_test_exists]: blueprint eq:ce:moment.
    Squaring gives one factor of the original cutoff in
    the bound on the derivative. *)
Theorem aer_fit_ring_test_exists :
  0 < rho -> exists chi c dc K, aer_fit_ring_test chi c dc K.
Proof.
move=> rp.
have ru : 114*rho < 116*rho by lra.
have uv : 116*rho <= 120*rho by lra.
have vw : 120*rho < 122*rho by lra.
have [chi [F [K [one off pos cls [der kp bound]]]]] :=
  @aer_fit_ring_weight R m (114*rho) (116*rho) (120*rho) (122*rho) ru uv vw.
pose c := fun x => chi x*chi x.
pose dc x := scalar_vector_product_linear_term (chi x) (chi x : R^o) (F x) (F x).
have value x h : dc x h = 2*chi x*F x h.
  rewrite /dc /scalar_vector_product_linear_term (linD (hom_eval_linear _))
    (linZ (hom_eval_linear _)) hom_compE.
  change (F x h*chi x+chi x*F x h = 2*chi x*F x h); ring.
exists chi, c, dc, K; constructor.
- by move=> x hx; rewrite /c (one x hx) mul1r.
- move=> x hx; split; first by rewrite /c (off x hx) mul0r.
  apply: hom_ext=> h.
  by rewrite value (off x hx) mulr0 mul0r (lin0 (hom_eval_linear _)).
- exact pos.
- by move=> x; rewrite /c expr2.
- exact (norm_class_scalar_product cls cls).
- move=> x; exact (norm_differential_scalar_product GN GA (der x) (der x)).
- exact kp.
move=> x h.
have cp := andP (pos x).
have good := mulr_ge0 (ler0n R 2) cp.1.
rewrite value normrM (ger0_norm good) -[2*chi x*K*_]mulrA.
exact (ler_wpM2l good (bound x h)).
Qed.
End FitRingSquare.
