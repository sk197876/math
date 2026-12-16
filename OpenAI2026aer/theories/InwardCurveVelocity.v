(** OpenAI (2026), Proposition 7.4. Two coordinate descriptions of a curve *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardCurveVelocity.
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

Local Notation C := (@scalar_coefficient_linear_map R E).
Local Notation J0 := [set t : R^o | 0 < t < 1].
Local Notation deriv := (@has_norm_differential R R^o E abs N J0).
Local Notation diff := (@has_norm_differential R R^o V abs NV J0).


(** Source for [aer_inward_curve_interior]: blueprint ce:weights. *)
Lemma aer_inward_curve_interior t :
  J0 t -> norm_domain_interior abs J0 t.
Proof.
move=> /andP[tp t1]; exists (Num.min t (1-t)); split; first by rewrite lt_min tp subr_gt0.
move=> h; rewrite lt_min !ltr_norml=> /andP[/andP[a _] /andP[_ b]].
by apply/andP; split; lra.
Qed.

(** Source for [aer_inward_curve_line]: blueprint ce:weights. *)
Lemma aer_inward_curve_line (v : E) t :
  J0 t -> deriv (C v) t (C v) /\ deriv (fun _ => v) t (C 0).
Proof.
move=> unit; have inside := aer_inward_curve_interior unit.
split; first exact (norm_differential_linear GA GN inside (scalar_coefficient_linear_bound GN v)).
have nil : C 0 = 0 by apply: hom_ext=> s; rewrite hom_zeroE; change (s *: (0:E) = 0); rewrite scaler0.
by rewrite nil; exact (@norm_differential_constant R R^o E abs N GA GN J0 t v inside).
Qed.

(** Source for [aer_inward_curve_derivatives]: blueprint ce:weights.
    Write the velocity and the acceleration after a change of
    coordinates. We evaluate each differential at the number one. *)
Lemma aer_inward_curve_derivatives
    (A : set E) (f : E -> V) (M : E -> H) (D : E -> Hom E H)
    (x u a : R -> E) :
  (forall z, A z -> has_norm_differential N NV A f z (M z)) ->
  (forall z, A z -> has_norm_differential N ON A M z (D z)) ->
  (forall t, J0 t -> A (x t)) ->
  (forall t, J0 t -> deriv x t (C (u t)) /\ deriv u t (C (a t))) ->
  forall t, J0 t -> exists L K : Hom R^o V,
    [ /\ diff (fun s => f (x s)) t L, L 1 = M (x t) (u t),
      diff (fun s => M (x s) (u s)) t K &
      K 1 = D (x t) (u t) (u t) + M (x t) (a t) ].
Proof.
move=> df dm into law t unit.
have [dx du] := law _ unit.
have hit := into _ unit.
have dl := @norm_differential_compose_on R R^o E V abs N NV GA GN GV J0 A x f
  t _ _ into dx (df _ hit).
have dh := @norm_differential_compose_on R R^o E H abs N ON GA GN GO J0 A x M
  t _ _ into dx (dm _ hit).
have [K [dk val]] := @aer_apply_differential R E V N NV GN GV ON GO (op m n)
  R^o abs GA J0 (fun s => M (x s)) u t _ _ dh du.
exists (hom_comp (M (x t)) (C (u t))), K; split=> //.
- change (M (x t) (1 *: u t) = M (x t) (u t)); by rewrite scale1r.
rewrite val hom_compE.
change (D (x t) (1 *: u t) (u t) + M (x t) (1 *: a t) = D (x t) (u t) (u t) + M (x t) (a t)).
by rewrite !scale1r.
Qed.

Variables (f g v w a b : R -> V).

(** Source for [aer_inward_curve_unique]: blueprint ce:weights.
    If two parametrisations describe the same curve on an open
    interval, the velocities and the accelerations agree there. *)
Theorem aer_inward_curve_unique :
  (forall t, J0 t -> f t = g t) ->
  (forall t, J0 t -> exists L K : Hom R^o V,
    [ /\ diff f t L, L 1 = v t, diff v t K & K 1 = a t ]) ->
  (forall t, J0 t -> exists L K : Hom R^o V,
    [ /\ diff g t L, L 1 = w t, diff w t K & K 1 = b t ]) ->
  forall t, J0 t -> a t = b t.
Proof.
move=> same hf hg.
have vel s (unit : J0 s) : v s = w s.
  have [L [_ [df vl _ _]]] := hf _ unit.
  have [P [_ [dg vp _ _]]] := hg _ unit.
  have eqn := norm_differential_unique GA GV (norm_differential_domain_agreement GA same df) dg.
  by rewrite -vl -vp eqn.
move=> t unit.
have [_ [K [_ _ dv vk]]] := hf _ unit.
have [_ [Q [_ _ dw vq]]] := hg _ unit.
have eqn := norm_differential_unique GA GV (norm_differential_domain_agreement GA vel dv) dw.
by rewrite -vk -vq eqn.
Qed.
End InwardCurveVelocity.
