(** OpenAI (2026), Lemma 8.1. Tangent coordinates at the centres of the covering balls. *)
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
From OpenAI2026aer Require Import InwardChartRadius BaseDistance InwardIsometry InwardAffine.
From Federer Require Import AdjointCriteria OrthonormalFrameMap.
From Allard Require Import AllardJacobians.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardTangent.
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
Variables (S W : set Y) (A : set X) (phi : V -> E) (psi : E -> V).
Hypothesis chart : is_norm_coordinate_system GV GN S W A phi psi 2%N.
Variables (C : V -> Hom V E) (M : E -> H).
Hypotheses (cm : norm_class GN GO A M 1%N)
  (dc : forall y, W y -> has_norm_differential NV N W phi y (C y))
  (dm : forall x, A x -> has_norm_differential N NV A psi x (M x)).
Variables (U : set Y) (s rho : V -> R) (u : V -> V).
Hypotheses (dist : @aer_base_distance R n U m S W s rho u)
  (normal : @aer_inward_normal R m n A psi rho) (origin : A 0).
Local Notation B0 := (@euclidean_inner_product R m).
Local Notation j := (fun x => J (M x)).
Local Notation b := (psi 0).
Hypothesis surface : @is_euclidean_submanifold R n m 2 S.
Local Notation L := (Hom E E).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation Tan := (norm_tangent_cone NV S).


(** Source for [aer_inward_tangent_basis]: blueprint st:centre and
    eq:in:bulksigned. Choose an orthonormal basis of the tangent
    plane at the new centre. Express it in the old coordinates
    with the derivative of the forward map. *)
Lemma aer_inward_tangent_basis z :
  A z -> exists P G : L,
    [ /\ cancel P G, cancel G P &
      forall v, NV (M z (P v)) = N v ].
Proof.
move=> az.
have [sy _] := norm_coordinate_backward_membership chart az.
have [inv fix0 image] := @aer_chart_tangent R m n S W A phi psi chart C M dc dm z az.
have [e [orth frame _ _ _]] := @aer_tangent_frame R n m S _ surface sy.
have [i [hi hie]] := orthonormal_frame_map_exists hB orth.
pose D := hom_of_linear i.
pose Q := hom_of_linear (inner_adjoint hA hB (@coordinate_basisP R m) i).
have cancel0 : cancel D Q.
  move=> v; rewrite /D /Q !hom_of_linearE.
  exact ((orthogonal_iff_adjoint_left_inverse hA
    (inner_adjointP hA hB (@coordinate_basisP R m) i)).1 hi v).
have proj v : tau (psi z) v = D (Q v).
  by rewrite frame (frame_projector_factor hie) /D /Q !hom_of_linearE.
have td v : Tan (psi z) (D v).
  have eqn : D v = tau (psi z) (D v) by rewrite proj cancel0.
  have [_ [W' [eqW [into _]]]] :=
    @allard_finite_tangent_projector_specification R n m S 2%N _ isT surface sy.
  rewrite eqn eqW; exact: into.
have fixed v : D (Q (M z v)) = M z v.
  rewrite -proj; apply: (height_projector_fixed surface sy).
  by rewrite image; exists v.
exists (hom_comp (C (psi z)) D), (hom_comp Q (M z)).
split=> v; rewrite !hom_compE.
- by rewrite (fix0 _ (td v)) cancel0.
- by rewrite fixed inv.
by rewrite (fix0 _ (td v)) /D hom_of_linearE (orthogonal_map_norm hA hB hi).
Qed.

(** Source for [aer_inward_close_metric]: blueprint st:centre and
    eq:in:bulksigned. Continuity at the original centre gives a
    common radius for all the centres of the covering balls. *)
Lemma aer_inward_close_metric :
  exists d, 0 < d /\ forall z, N z <= d ->
    A z /\ forall v, `|NV (M z v)-N v| <= (1/6)*N v.
Proof.
have ep : (0:R) < 1/6 by lra.
have [[a [ap inside]] cont] := norm_class_continuous cm origin.
have [c [cp near]] := cont _ ep.
have pos : 0 < Num.min a c by rewrite lt_min ap cp.
exists (Num.min a c/2); split; first by lra.
move=> z nz.
have bound : N z < Num.min a c by lra.
rewrite lt_min in bound; move/andP: bound=> [za zc].
have member := inside z za.
have close := near _ member zc.
rewrite add0r in member close.
split=> // v.
have high := norm_operator_bound (op m n (M z-M 0)) v.
rewrite (linB (hom_eval_linear _)) in high.
have diff := inner_norm_reverse_triangle hB (M z v) (M 0 v).
rewrite (@aer_inward_isometry R m n S W A phi psi chart C M cm dc dm U s rho u dist normal origin) in diff.
exact (le_trans diff (le_trans high (ler_wpM2r (inner_norm_nonnegative hA _) (ltW close)))).
Qed.

(** Source for [aer_inward_tangent_change]: blueprint st:centre and
    eq:in:bulksigned. Only a fixed numerical bound on the two
    operator norms is needed for transferring the tests. *)
Theorem aer_inward_tangent_change :
  exists d, 0 < d /\ forall z, N z <= d ->
    A z /\ exists P G : L,
      @aer_inward_change R E N P G /\ forall v, NV (M z (P v)) = N v.
Proof.
have [d [dp near]] := aer_inward_close_metric.
exists d; split=> // z nz.
have [az close] := near _ nz.
have [P [G [cancel0 cancel1 iso]]] := aer_inward_tangent_basis az.
split=> //; exists P, G; split=> //; constructor=> // v.
- have le := close (P v); rewrite iso ler_norml in le.
  by move/andP: le=> [low _]; lra.
have le := close v; rewrite ler_norml in le.
have same := iso (G v); rewrite cancel1 in same.
by move/andP: le=> [_ high]; have := inner_norm_nonnegative hA v; lra.
Qed.
End InwardTangent.
