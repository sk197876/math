(** OpenAI (2026), Lemma 2.2, blueprint lt:new-divergence.
    The trace of a field in local coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialDirectional
  InnerNorm InnerMetric InnerProductUP InnerProductLaws HomInner
  HomInnerCoordinates AdjointUP Adjoint OrthonormalFamilies TraceDefinition TraceCyclic
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates EuclideanHomOperator.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors AllardGrassmann.
From Federer Require Import EuclideanExteriorGramAnalytic EuclideanLinearJacobian
  TangentIsometryPartialJacobian EuclideanOrthonormalJacobian EuclideanLinearMaps ExteriorNorm
  TopMiddleJacobianComposition HomCompositionDeterminant OrthogonalMaps OrthonormalFrameMap
  NormAnalyticUP NormAnalyticLocal NormAnalyticOperations ScalarNormalizationRegularity
  NormDifferentialLine NormedCurveDerivativeUP RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives.
From Allard Require Import AllardJacobians.

From Federer Require Import LinearBasis FiniteDualDimension Annihilator
  NormDifferentialScalarProduct.
From OpenAI2026aer Require Import ChartJacobian.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChartTrace.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R m).
Local Notation V := (R_n R n).
Local Notation H := (Hom E V).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hA).
Local Notation GN := (inner_norm_real_norm hA).
Local Notation ON := (@euclidean_operator_norm R m n).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation J := (@euclidean_linear_jacobian R m n m).
Local Notation G := (projection_grassmann R n m).
Local Notation P S := (set_val (S : G) : Hom V V).
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).
Local Notation Id := (hom_of_linear (linear_id V)).
Local Notation bm := (@coordinate_basisP R m).
Local Notation bn := (@coordinate_basisP R n).
Local Notation tr := (@trace_Hom R (euclidean_two_nonzero R) E _
  (@coordinate_basis R m) bm).
Local Notation Tr := (@trace_Hom R (real_two_nonzero R) V _
  (@coordinate_basis R n) bn).

(** Source for [aer_rectangular_trace]: blueprint lt:new-divergence,
    eq:lt:div:trace. Expand both traces in the coordinate bases,
    as in Federer (1969), 1.4.5, p. 21. *)
Lemma aer_rectangular_trace (M : H) (C : Hom V E) :
  Tr (hom_comp M C) = tr (hom_comp C M).
Proof.
rewrite !trace_HomE.
transitivity (\sum_(i < n) \sum_(j < m)
  (dual_basis bm j (C (coordinate_basis R i)) : R) * dual_basis bn i (M (coordinate_basis R j))).
- apply: eq_bigr=> i _; rewrite hom_compE [in LHS](basis_vector_expansion bm (C _)).
  rewrite (big_morph M (linD (hom_linear M)) (lin0 (hom_linear M))).
  rewrite (big_morph (dual_basis bn i) (linD (hom_linear _)) (lin0 (hom_linear _))).
  by apply: eq_bigr=> j _; rewrite (linZ (hom_linear M)) (linZ (hom_linear _)).
rewrite exchange_big.
apply: eq_bigr=> j _; rewrite hom_compE [in RHS](basis_vector_expansion bn (M _)).
rewrite (big_morph C (linD (hom_linear C)) (lin0 (hom_linear C))).
rewrite (big_morph (dual_basis bm j) (linD (hom_linear _)) (lin0 (hom_linear _))).
by apply: eq_bigr=> i _; rewrite (linZ (hom_linear C)) (linZ (hom_linear _)) mulrC.
Qed.
Variables (S : G) (M : H) (C : Hom V E).
Hypotheses (fixed : forall x, P S (M x) = M x) (inv : cancel M C).

(** Source for [aer_chart_trace]: blueprint lt:new-divergence,
    eq:lt:div:trace. The differential of the forward chart is
    needed only on the tangent space. *)
Lemma aer_chart_trace (D : Hom E E) :
  IP (hom_comp M (hom_comp D C)) (P S) = tr D.
Proof.
rewrite (allard_2_3_5 (projection_grassmannP S) _).2.
have comp : hom_comp (hom_comp M (hom_comp D C)) (P S) =
    hom_comp M (hom_comp D (hom_comp C (P S))).
  by apply: hom_ext=> x; rewrite !hom_compE.
rewrite comp aer_rectangular_trace.
congr (tr _); by apply: hom_ext=> x; rewrite !hom_compE fixed inv.
Qed.

(** Source for [aer_chart_weighted_trace]: blueprint lt:new-divergence,
    eq:lt:div:euclid. H0 is the derivative of the chart differential
    in the direction of the coordinate field. *)
Theorem aer_chart_weighted_trace (D : Hom E E) (F : Hom V V)
    (H0 : H) (L : Hom H R^o) :
  has_norm_differential ON abs [set L : H | injective L] J M L ->
  (forall v, F (M v) = M (D v) + H0 v) ->
  L H0 + J M * tr D = IP F (P S) * J M.
Proof.
move=> dj eqn.
pose A := hom_comp M (hom_comp D C).
have same : hom_comp (F-A) M = H0.
  apply: hom_ext=> x; rewrite hom_compE (linB (hom_eval_linear _)) eqn.
  by rewrite /A !hom_compE inv addrAC subrr add0r.
have value := @aer_jacobian_factor_differential R m n S M (F-A) L fixed dj.
rewrite same (bilBl (inner_bilinear (hom_inner_productP hB hB bn))) /A aer_chart_trace in value.
by rewrite value mulrBr subrK mulrC.
Qed.
End ChartTrace.
