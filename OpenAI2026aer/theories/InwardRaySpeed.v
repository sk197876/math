(** OpenAI (2026), Proposition 7.4. Conservation of speed in a radial chart *)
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
From Federer Require Import CriticalManifoldClassLaws RelativeClassUP.
From OpenAI2026aer Require Import TangentRegularity VariationContinuity
  InwardAcceleration InwardGauss InwardSecondProjection.
From Federer Require Import ContinuousMultilinearUP ContinuousMultilinearNorm
  ContinuousMultilinearOne ContinuousMultilinearSealed ContinuousMultilinearBilinearLift
  NormRegularityDerivativeField.
From Federer Require Import NormDifferentialConvexBound NormedPrimitiveCell
  NormOpenDomainLaws NormDifferentialChain NormHigherCurveDerivativeUP.
From OpenAI2026aer Require Import InwardRayConstant.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardRaySpeed.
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

Variable A : set E.
Local Notation diff f x L := (has_norm_differential N abs A f x L).
Local Notation Id := (hom_of_linear (linear_id E)).


(** Source for [aer_inward_ray_product]: blueprint ce:weights.
    We use the product rule both for the scalar product in
    the parameter space and for that in the ambient space. *)
Lemma aer_inward_ray_product (f g : E -> V) x (L K : H) :
  has_norm_differential N NV A f x L ->
  has_norm_differential N NV A g x K ->
  exists J0, diff (fun z => B (f z) (g z)) x J0 /\
    forall v, J0 v = B (L v) (g x) + B (f x) (K v).
Proof.
move=> df dg.
have high y z : `|B y z| <= 1 * (NV y * NV z) by rewrite mul1r; exact: inner_cauchy.
have rule := @norm_differential_bilinear_product R E V V R^o N NV NV abs GN GV GV GA
  B (inner_bilinear hB) 1 A f g x L K ler01 high df dg.
by eexists; split; first exact rule.
Qed.

(** Source for [aer_inward_ray_identity]: blueprint ce:weights. *)
Lemma aer_inward_ray_identity (x : E) :
  norm_domain_interior N A x -> has_norm_differential N N A id x Id.
Proof.
move=> inside.
have bi : norm_bounded_linear N N Id.
  exists 1; split; first exact: ler01.
  by move=> v; rewrite mul1r hom_of_linearE.
exact (norm_differential_linear GN GN inside bi).
Qed.

Variables (M : E -> H) (D : E -> Hom E H).
Hypotheses (der : forall x, A x -> has_norm_differential N ON A M x (D x))
  (ray : forall x, A x -> forall t : R, 0 <= t <= 1 -> A (t *: x))
  (initial : forall x, B (M 0 x) (M 0 x) = B0 x x)
  (orth : forall x, A x -> forall w, B (D x x x) (M x w) = 0).

(** Source for [aer_inward_ray_normal]: blueprint ce:weights.
    Divide out the two factors of the parameter. *)
Lemma aer_inward_ray_normal x w t :
  A x -> 0 < t <= 1 -> B (D (t *: x) x x) (M (t *: x) w) = 0.
Proof.
move=> ax /andP[tp t1].
have hit := @ray _ ax t (introT andP (conj (ltW tp) t1)).
have eqn := @orth _ hit w.
rewrite (linZ (hom_linear (D (t *: x)))) (linZ (hom_eval_linear _)) (linZ (hom_linear _))
  !(inner_scalel hB) in eqn.
by move/eqP: eqn; rewrite !mulf_eq0 (negbTE (lt0r_neq0 tp)) /= => /eqP.
Qed.

(** Source for [aer_inward_ray_speed]: blueprint ce:weights.
    On a ray the velocity is tangent and the acceleration is
    normal. The derivative of the squared speed is therefore
    zero. *)
Theorem aer_inward_ray_speed x :
  A x -> B (M x x) (M x x) = B0 x x.
Proof.
move=> ax; rewrite -initial.
apply: (@aer_inward_ray_constant R E N GN A x (fun y => B (M y x) (M y x))).
move=> t unit.
have d := @der _ (@ray x ax t unit).
have [P [dp rule]] := @aer_fixed_differential R E V N NV GN GV ON GO (op m n)
  E N GN A M _ _ x d.
have [L [dl val]] := aer_inward_ray_product dp dp.
exists L; split=> // tp.
have t1 := (andP unit).2.
by rewrite val rule (inner_symmetric hB (M _ x))
  (@aer_inward_ray_normal x x t ax (introT andP (conj tp t1))) addr0.
Qed.
End InwardRaySpeed.
