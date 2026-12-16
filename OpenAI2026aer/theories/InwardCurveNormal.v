(** OpenAI (2026), Proposition 7.4. Normal acceleration on a smaller coordinate ball *)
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
From OpenAI2026aer Require Import InwardCurveVelocity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardCurveNormal.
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

Variables (A : set E) (r : R) (f g : E -> V) (M P : E -> H)
  (D K : E -> Hom E H) (Q : V -> Hom V V).
Local Notation ball := [set x | N x < r].
Local Notation line := (@scalar_coefficient_linear_map R E).
Local Notation full := (@has_norm_differential R R^o E abs N setT).
Hypotheses
  (df : forall z, A z -> has_norm_differential N NV A f z (M z))
  (dm : forall z, A z -> has_norm_differential N ON A M z (D z))
  (dg : forall z, ball z -> has_norm_differential N NV ball g z (P z))
  (dp : forall z, ball z -> has_norm_differential N ON ball P z (K z))
  (pair : forall z, ball z -> forall w v, B (Q (g z) v) (P z w) = B v (P z w)).


(** Source for [aer_inward_curve_ball]: blueprint ce:weights. *)
Lemma aer_inward_curve_ball (s : R) x t :
  N x < s -> 0 <= t <= (1:R) -> N (t *: x) < s.
Proof.
move=> small /andP[lo hi]; rewrite inner_normZ (ger0_norm lo).
exact (le_lt_trans (ler_piMl (inner_norm_nonnegative hA _) hi) small).
Qed.

(** Source for [aer_inward_curve_normal]: blueprint ce:weights.
    Compare the acceleration in the given coordinates with its
    expression in the exponential coordinates. In the first
    expression the tangential terms cancel. *)
Lemma aer_inward_curve_normal v (x u a : R -> E) :
  ball v ->
  (forall t, 0 <= t <= 1 ->
    [ /\ f (x t) = g (t *: v), A (x t), full x t (C (u t)),
      full u t (C (a t)) &
      M (x t) (a t) = - Q (f (x t)) (D (x t) (u t) (u t)) ]) ->
  forall t, J0 t -> forall w, B (K (t *: v) v v) (P (t *: v) w) = 0.
Proof.
move=> small law.
have closed t (ut : J0 t) : 0 <= t <= 1.
  by move: ut=> /andP[lo hi]; rewrite (ltW lo) (ltW hi).
have same t (ut : J0 t) : f (x t) = g (line v t).
  by have [ok _ _ _ _] := law _ (closed _ ut).
have hit t (ut : J0 t) : A (x t) by have [_ ok _ _ _] := law _ (closed _ ut).
have der t (ut : J0 t) : deriv x t (C (u t)) /\ deriv u t (C (a t)).
  have [_ _ dx du _] := law _ (closed _ ut).
  have inside := @aer_inward_curve_interior R t ut.
  split; [exact (norm_differential_restrict (fun _ _ => I) inside dx) |
    exact (norm_differential_restrict (fun _ _ => I) inside du)].
have left := @aer_inward_curve_derivatives R m n A f M D x u a df dm hit der.
have right := @aer_inward_curve_derivatives R m n ball g P K (line v)
  (fun _ => v) (fun _ => 0) dg dp
  (fun t ut => @aer_inward_curve_ball r v t small (closed _ ut))
  (fun t ut => @aer_inward_curve_line R m v t ut).
move=> t unit w.
have eqn := @aer_inward_curve_unique R n (fun t => f (x t)) (fun t => g (line v t))
  (fun t => M (x t) (u t)) (fun t => P (line v t) v)
  (fun t => D (x t) (u t) (u t) + M (x t) (a t))
  (fun t => K (line v t) v v + P (line v t) 0) same left right t unit.
have [pos _ _ _ accel] := law _ (closed _ unit).
have inside : ball (t *: v) := @aer_inward_curve_ball r v t small (closed _ unit).
change (D (x t) (u t) (u t) + M (x t) (a t) = K (t *: v) v v + P (t *: v) 0) in eqn.
rewrite accel pos (lin0 (hom_linear (P _))) addr0 in eqn.
by rewrite -eqn (bilBl (inner_bilinear hB)) (@pair _ inside) subrr.
Qed.

(** Source for [aer_inward_curve_half]: blueprint ce:weights.
    For a point in the half-ball choose twice the coordinate
    vector as initial velocity. The point occurs at time
    one half, in the interior of the time interval. *)
Theorem aer_inward_curve_half :
  (forall v, ball v -> exists x u a : R -> E, forall t, 0 <= t <= 1 ->
    [ /\ f (x t) = g (t *: v), A (x t), full x t (C (u t)),
      full u t (C (a t)) &
      M (x t) (a t) = - Q (f (x t)) (D (x t) (u t) (u t)) ]) ->
  forall y, N y < r/2 -> forall w, B (K y y y) (P y w) = 0.
Proof.
move=> curves y small w.
have two : 0 < (2:R) by rewrite ltr0n.
have half : J0 (1/2) by apply/andP; split; lra.
have big : ball (2 *: y) by rewrite /= inner_normZ (gtr0_norm two); lra.
have [x [u [a law]]] := curves _ big.
have eqn := @aer_inward_curve_normal _ x u a big law _ half w.
rewrite !scalerA (divfK (lt0r_neq0 two)) !scale1r (linZ (hom_linear (K y))) (linZ (hom_eval_linear _))
  (linZ (hom_linear _)) !(inner_scalel hB) in eqn.
by move/eqP: eqn; rewrite !mulf_eq0 (negbTE (lt0r_neq0 two)) /= => /eqP.
Qed.
End InwardCurveNormal.
