(** OpenAI (2026), Lemma 8.1. Projection of the radial acceleration onto the tangent plane. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialDirectional
  InnerNorm InnerMetric InnerProductUP InnerProductLaws HomInner
  HomInnerCoordinates AdjointUP Adjoint OrthonormalFamilies TraceDefinition TraceCyclic
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates EuclideanHomOperator EuclideanLinearJacobian EuclideanLinearMaps
  TangentConeUP ScalarNormalizationRegularity NormDifferentialArithmetic NormDifferentialLinear.
From Federer Require Import NormCoordinateSystemUP NormCoordinateTangent
  ContinuousOperatorUP NormOperatorNormUP NormRegularityBilinear.
From OpenAI2026aer Require Import OperatorCalculus ChartJacobian.

From Federer Require Import NormDifferentialScalarProduct NormDifferentialLocal
  ProductInnerDifferential TraceDefinition.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors AllardGrassmann AllardFiniteTangentProjector
  AllardFiniteMeanCurvature.
From Federer Require Import EuclideanSubmanifoldUP EllipticScalarGradient.
From OpenAI2026aer Require Import ShapeTrace.
From MK2 Require Import HeightCurvatureSecondForm.
From Simon1983 Require Import ChartTangentDifferential WeightedCoordinateDivergence.
From OpenAI2026aer Require Import ChartCoordinates ChartTrace CoordinateTest
  FieldLocalisation CoordinateGradient TangentTensor.
From Federer Require Import NormMetric NormRegularityLocal
  NormClassOneRestriction NormClassOneActualField InnerNormInequalities NormCompactFunctionBound
  NormBoundedLinearTopology EuclideanDistributionMeasureContext.

From Federer Require Import TangentIsometryPartialJacobian OrthogonalMaps InnerNormDifferential.
From OpenAI2026aer Require Import InwardChartRadius BaseDistance.

From Federer Require Import NormedCurveDerivativeUP NormDifferentialBilinearProduct
  NormBilinearDifferentialAlgebra NormBoundedBilinearUP InnerCauchy.
From OpenAI2026aer Require Import InwardIsometry.
From Federer Require Import OrthogonalInjectionSpaces.
From OpenAI2026aer Require Import InwardSecondOrder.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardSecondProjection.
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
Local Notation NV := (inner_norm hB).
Local Notation GV := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hA).
Local Notation Y := (inner_metric_space hB).
Local Notation OI := (@euclidean_operator_norm R n m).
Local Notation GI := (@euclidean_operator_norm_is_norm R n m).
Local Notation op d s := (continuous_operator_norm_laws
  (@euclidean_hom_operator_space R d s)).
Local Notation H1 := (Hom V V).
Local Notation OV := (@euclidean_operator_norm R n n).
Local Notation G1 := (@euclidean_operator_norm_is_norm R n n).
Local Notation B0 := (@euclidean_inner_product R m).
Local Notation basis i := (@coordinate_basisP R i).
Local Notation h i := (@euclidean_inner_productP R i).
Local Notation B1 i := (@euclidean_inner_product R i).
Local Notation O i j := (@euclidean_operator_norm R i j).
Local Notation T i := (R_n R i).


(** Source for [aer_inward_operator_composition]: blueprint in:collar.
    Use the same operator norms for all three dimensions. *)
Lemma aer_inward_operator_composition i j k (F : Hom (T j) (T k)) (G : Hom (T i) (T j)) :
  O i k (hom_comp F G) <= O j k F * O i j G.
Proof.
exact (@hom_operator_norm_comp_general R (T i) (T j) (T k) (B1 i) (B1 j) (B1 k)
  (h i) (h j) (h k) i _ j _ (basis i) (basis j) F G).
Qed.

Variables (A : set X) (P : E -> H) (D : Hom E H) (Q : E -> H1).
Hypotheses (zero : A 0) (cp : norm_class GN GO A P 2%N)
  (cq : norm_class GN G1 A Q 2%N) (nil : P 0 = 0)
  (dp : has_norm_differential N ON A P 0 D)
  (normal : forall v w, Q 0 (D v w) = 0).
Local Notation F := (fun x => hom_comp (Q x) (P x)).

(** Source for [aer_inward_second_projection]: blueprint in:collar.
    In the product rule the first term contains the radius vector
    at zero and the second contains the tangential component of
    the acceleration at zero. Both terms vanish. *)
Lemma aer_inward_second_projection : @aer_inward_quadratic R E H N ON A F.
Proof.
have high g f : ON (hom_comp g f) <= 1 * (OV g * ON f).
  by rewrite mul1r; exact: aer_inward_operator_composition.
have bb : norm_bounded_bilinear OV ON ON (@hom_comp R E V V).
  split; first exact (@hom_comp_bilinear R E V V).
  by exists 1; split=> //; exact: ler01.
have reg := @norm_class_bilinear R E H1 H H N OV ON ON GN G1 GO GO A Q P
  (@hom_comp R E V V) 2 bb cq cp.
have value : F 0 = 0.
  by apply: hom_ext=> v; rewrite hom_compE nil !hom_zeroE (lin0 (hom_linear _)).
apply: (@aer_inward_second_order R E H N ON GN GO A F zero reg value).
have [G dg] := (@norm_class_firstP R E H1 N OV GN G1 A Q).1 (norm_class_lower (leqnSn 1) cq).
have rule := @norm_differential_bilinear_product R E H1 H H N OV ON ON GN G1 GO GO
  (@hom_comp R E V V) (@hom_comp_bilinear R E V V) 1 A Q P 0 (G 0) D
  ler01 high (norm_class_one_differential dg zero) dp.
have rule0 (L : Hom E H) : has_norm_differential N ON A F 0 L ->
    (forall v w, L v w = G 0 v (P 0 w)+Q 0 (D v w)) ->
    has_norm_differential N ON A F 0 0.
  move=> dl eqn.
  have nilL : L = 0.
    by apply: hom_ext=> v; apply: hom_ext=> w; rewrite eqn nil !hom_zeroE
      (lin0 (hom_linear _)) normal add0r.
  by rewrite -nilL.
by apply: (rule0 _ rule).
Qed.

Variable K : E -> Hom V E.
Hypothesis ck : norm_class GN GI A K 1%N.

(** Source for [aer_inward_second_pullback]: blueprint in:collar.
    The local left inverse of the coordinate derivative is
    composed with the tangent projection. This composition
    only requires one derivative. *)
Theorem aer_inward_second_pullback :
  @aer_inward_quadratic R E H1 N OV A
    (fun x => hom_comp (F x) (hom_comp (K x) (Q x))).
Proof.
have high g f : OI (hom_comp g f) <= 1 * (OI g * OV f).
  by rewrite mul1r; exact: aer_inward_operator_composition.
have bb : norm_bounded_bilinear OI OV OI (@hom_comp R V V E).
  split; first exact (@hom_comp_bilinear R V V E).
  by exists 1; split=> //; exact: ler01.
have reg := @norm_class_bilinear R E (Hom V E) H1 (Hom V E) N OI OV OI GN GI G1 GI
  A K Q (@hom_comp R V V E) 1 bb ck (norm_class_lower (leqnSn 1) cq).
exact (@aer_inward_second_product R E H N ON GN GO A F (Hom V E) H1 OI OV GI G1
  _ (@hom_comp R V E V) (@hom_comp_bilinear R V E V)
  (@aer_inward_operator_composition n m n) zero aer_inward_second_projection reg).
Qed.
End InwardSecondProjection.
