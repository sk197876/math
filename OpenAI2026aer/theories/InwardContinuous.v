(** OpenAI (2026), Lemma 8.1. Continuity of tests on the open chart ball. *)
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
  FieldLocalisation CoordinateGradient TangentTensor InwardCompactBounds InwardChartTrace InwardChartBounds
  InwardPoint InwardChartRadius InwardMultiplier InwardGradient InwardRank InwardDecomposition
  InwardCollarDepth InwardCutoffProfile MeanCutoff RadialKernel RadialWeights
  ScalarHorizontal BaseDistance VariationContinuity ChartLocal InwardDual BundleCut ScalarWeight InwardThinSource.
From Federer Require Import RealMetricBackground NormHigherCurveDerivativeUP.
From Federer Require Import HomOperatorNorm HomNormBound.
From Federer Require Import NormMetric NormRegularityLocal
  NormClassOneRestriction NormClassOneActualField InnerNormInequalities NormCompactFunctionBound
  NormBoundedLinearTopology EuclideanDistributionMeasureContext EuclideanClosedSupportTubeNorm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardContinuous.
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
Variables (U : set Y) (s rho : V -> R) (u : V -> V).
Hypotheses (surface : @is_euclidean_submanifold R n m 2 S)
  (dist : @aer_base_distance R n U m S W s rho u)
  (normal : @aer_inward_normal R m n A psi rho).
Variable r : R.
Hypotheses (rp : 0 < r) (far : forall y, S y -> ~ W y -> r^+2 <= s y).
Local Notation line := (real_line_metric R).
Local Notation ball := [set x : E | N x^+2 < r^+2].
Local Notation test := (@aer_inward_continuous R Y S s r).


(** Source for [aer_inward_base_nonnegative]: blueprint in:collar.
    On the chart s is the squared distance, and outside it s is
    at least the squared radius. *)
Lemma aer_inward_base_nonnegative y : S y -> 0 <= s y.
Proof.
move=> sy.
case: (pselect (W y))=> wy.
- by rewrite (aer_distance_square dist sy wy) sqr_ge0.
exact (le_trans (sqr_ge0 r) (@far y sy wy)).
Qed.

(** Source for [aer_inward_base_inside]: blueprint in:collar.
    The open ball in the reference surface is contained in the
    chart. Its pullback is the ordinary open coordinate ball. *)
Lemma aer_inward_base_inside y :
  S y -> s y < r^+2 -> [ /\ W y, s y = N (phi y)^+2 & ball (phi y) ].
Proof.
move=> sy low.
have wy : W y.
  apply: contrapT=> out.
  by move: low; rewrite ltNge (@far y sy out).
have ax := norm_coordinate_forward_range chart wy.
have eqn := aer_inward_chart_square chart dist normal ax.
rewrite (norm_coordinate_base_inverse chart sy wy) in eqn.
by split=> //; rewrite /= -eqn.
Qed.

(** Source for [aer_inward_chart_continuous]: blueprint eq:in:bulkvariation.
    Test continuity after returning from the coordinate ball. *)
Lemma aer_inward_chart_continuous (f : E -> R) (g : V -> R) :
  norm_class_zero N abs ball f ->
  (forall y, S y -> W y -> g y = f (phi y)) -> test g.
Proof.
move=> cf onbase Z y cy into near.
have point z := aer_inward_base_inside (into z) (near z).
have image z : W (y z) by have [w _ _] := point z.
have same : (fun z => g (y z)) = (fun z => f (phi (y z))).
  by apply: funext=> z; exact (onbase _ (into z) (image z)).
rewrite same=> z.
have [wy _ bx] := point z.
have cp := @aer_euclidean_class_continuous R n m W phi (y z)
  (norm_class_continuous (norm_coordinate_class_forward chart)) wy.
exact (continuous_comp (continuous_comp (cy z) cp)
  (@aer_scalar_continuous_at R m ball f (phi (y z)) cf bx)).
Qed.

(** Source for [aer_inward_multiplier_continuous]: blueprint in:collar.
    The multiplier has no prescribed extension to the outer sphere. *)
Lemma aer_inward_multiplier_continuous (a : V -> R) :
  aer_inward_unit r (fun x => a (psi x)) -> test a.
Proof.
move=> [G [dg _]].
apply: (aer_inward_chart_continuous (norm_class_one_zero dg))=> y sy wy.
by rewrite (norm_coordinate_base_inverse chart sy wy).
Qed.

(** Source for [aer_inward_multiplier_size]: blueprint eq:in:bulkvariation.
    Restrict the pointwise estimate to the open ball. *)
Lemma aer_inward_multiplier_size (a : V -> R) :
  aer_inward_unit r (fun x => a (psi x)) ->
  forall y, S y -> s y < r^+2 -> `|a y| <= 1.
Proof.
move=> [G [_ cap]] y sy inside.
have [wy _ bx] := aer_inward_base_inside sy inside.
have le := (cap _ bx).1.
by rewrite (norm_coordinate_base_inverse chart sy wy) in le.
Qed.

(** Source for [aer_inward_divergence_continuous]: blueprint eq:in:thinmass.
    On the reference surface the projected trace of the
    differential is continuous. *)
Lemma aer_inward_divergence_continuous (Z : V -> V) (D : V -> Hom V V) :
  is_norm_class_one_field NV NV setT Z D ->
  test (@aer_base_divergence R m n S D).
Proof.
move=> field T y cy into near.
have cd := @aer_divergence_continuous R n m S Z D surface field T y cy into.
have eqn : (fun z => @aer_base_divergence R m n S D (y z)) =
    (fun z => hom_inner hB hB (@coordinate_basisP R n) (D (y z))
      (@allard_finite_tangent_projector R n m S (y z))).
  by apply: funext=> z; rewrite /aer_base_divergence (asboolT (into z)).
by rewrite eqn.
Qed.

Variables (f df : R -> R) (M0 : R).
Hypothesis profile : aer_inward_profile f df M0.
Variables (p : nat) (h : R).
Hypothesis p3 : (3 <= p)%N.

(** Source for [aer_inward_thin_continuous]: blueprint eq:in:thinmass.
    Pull back the thin weight using squared radii. *)
Lemma aer_inward_thin_continuous :
  test (fun y => aer_inward_thin p r h f (s y)).
Proof.
have [P [dp _]] := @aer_inward_thin_field R m f df M0 profile p r h p3 rp.
have dA := norm_class_one_field_open_restriction (fun _ _ => I) (aer_inward_domain rp) dp.
apply: (aer_inward_chart_continuous (norm_class_one_zero dA))=> y sy wy.
have eqn := aer_inward_chart_square chart dist normal (norm_coordinate_forward_range chart wy).
by rewrite (norm_coordinate_base_inverse chart sy wy) in eqn; rewrite eqn.
Qed.

(** Source for [aer_inward_bulk_continuous]: blueprint eq:in:bulkvariation.
    The complement of the thin weight is also continuous. *)
Lemma aer_inward_bulk_continuous :
  test (fun y => aer_inward_bulk p r h f (s y)).
Proof.
apply: (@aer_inward_continuous_sub R Y S s r (fun y => aer_phi p r (s y))
  _ _ aer_inward_thin_continuous).
have [P [dp _]] := @aer_inward_radius R m _ _ (aer_phi_scalar_field r p3).
have dA := norm_class_one_field_open_restriction (fun _ _ => I) (aer_inward_domain rp) dp.
apply: (aer_inward_chart_continuous (norm_class_one_zero dA))=> y sy wy.
have eqn := aer_inward_chart_square chart dist normal (norm_coordinate_forward_range chart wy).
by rewrite (norm_coordinate_base_inverse chart sy wy) in eqn; rewrite eqn.
Qed.
End InwardContinuous.
