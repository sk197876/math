(** OpenAI (2026), Corollary 7.5, blueprint ce:constancy.
    A scalar test times a constant coordinate vector. *)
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
From OpenAI2026aer Require Import ChartCoordinates ChartTrace.

From Federer Require Import NormMetric NormClassOneDirectionalField SmoothCompactSet
  NormClassZeroTopology InnerNormTopologyAdapters EuclideanClosedSupportTubeNorm
  NormBoundedLinearTopology MetricSubsetBackground RealMetricBackground
  EuclideanDistributionMeasureContext ScalarClassZeroMeasurable.
From OpenAI2026aer Require Import BundleCut.
From OpenAI2026aer Require Import CoordinateTest.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CoordinateGradient.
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
Hypotheses (cc : norm_class GV GI W C 1%N) (cm : norm_class GN GO A M 1%N)
  (dc : forall y, W y -> has_norm_differential NV N W phi y (C y))
  (dm : forall x, A x -> has_norm_differential N NV A psi x (M x)).
Local Notation tr := (@trace_Hom R (euclidean_two_nonzero R) E _
  (@coordinate_basis R m) (@coordinate_basisP R m)).
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).

Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation a := (fun x => J (M x)).
Local Notation AX := (real_norm_metric_space GN).
Local Notation AY := (real_norm_metric_space GV).
Local Notation gradient := (@elliptic_scalar_gradient R m setT).
Local Notation line := (real_line_metric R).

(** Source for [aer_euclidean_class_continuous]: blueprint
    ce:constancy. Use the same topology on the parameter space
    for the differential and for the measure. *)
Lemma aer_euclidean_class_continuous x :
  norm_class_zero N NV A psi -> A x -> {for x, continuous (psi : X -> Y)}.
Proof.
move=> smooth ax.
have cp := @norm_class_zero_continuous_at R E V N NV GN GV A psi x smooth ax.
move=> B0 hb.
exact (@euclidean_distribution_inner_to_norm R m x _
  (cp _ (@euclidean_distribution_norm_to_inner R n (psi x) _ hb))).
Qed.

(** Source for [aer_chart_compact_image]: blueprint ce:constancy,
    compact support of the test on the surface. *)
Lemma aer_chart_compact_image (K : set X) :
  compact K -> K `<=` A -> @compact [the topologicalType of Y] (psi @` K).
Proof.
move=> ck ka; apply: continuous_compact ck.
apply: continuous_in_subspaceT=> x kx.
exact: (aer_euclidean_class_continuous (norm_class_continuous (norm_coordinate_class_backward chart))
  (ka _ (set_mem kx))).
Qed.

Variables (K : set AX) (f : E -> R^o).
Hypotheses (ck : compact K) (ka : K `<=` A) (cf : norm_class_all_orders GN GA setT f)
  (off : forall x, ~ K x -> f x = 0).

(** Source for [aer_coordinate_gradient]: blueprint ce:constancy,
    first display. The gradient here is the differential of a scalar
    test. Its value on the ith basis vector is the ith partial derivative. *)
Lemma aer_coordinate_gradient (v : E) :
  [ /\ continuous (fun x : X => (gradient f x v : line)),
    forall x, ~ K x -> gradient f x v = 0 &
    forall x, has_norm_differential N abs setT f x (gradient f x) ].
Proof.
have [D field] := (@norm_class_firstP R E R^o N abs GN GA setT f).1 (cf 1%N).
have df x := @norm_class_one_differential _ _ _ _ _ _ _ _ field x I.
have same : gradient f = D by apply: funext=> x; exact (elliptic_scalar_gradient_correct (df x)).
rewrite same; split=> //.
- move=> x.
  exact: (@aer_scalar_continuous_at R m setT (fun y => D y v) x
    (@norm_class_one_directional_continuous R E R^o N abs GN GA setT f D v field) I).
move=> x out.
pose C0 := @Build_smooth_compact_set R E N GN setT K (fun _ _ => I) ck.
by rewrite (@norm_differential_zero_off_compact R E R^o N abs GN GA C0 f D off df x out).
Qed.
(** Source for [aer_coordinate_gradient_test]: blueprint
    ce:constancy, first display. The rank one differential has
    trace equal to the directional derivative of f. *)
Theorem aer_coordinate_gradient_test (v : E) :
  @is_euclidean_submanifold R n m 2 S ->
  exists (g : V -> V) (F : V -> Hom V V),
    [ /\ is_norm_class_one_field NV NV W g F,
      forall y, S y -> W y -> ~ (psi @` K) y -> g y = 0 &
      forall y, S y -> W y -> IP (F y) (tau y) = gradient f (phi y) v / a (phi y) ].
Proof.
move=> surface.
pose Z x := f x *: v.
have interior x (ax : A x) := (norm_class_continuous cm ax).1.
have cfA := norm_class_open_restriction (fun x (_ : A x) => I) interior (cf 1%N).
have cv := @norm_class_constant R E E N N GN GN A v 1 interior.
have cz := @norm_class_scalar_product R E E N N GN GN A f _ 1 cfA cv.
pose g := @aer_coordinate_test R m n phi M Z.
have cg := @aer_coordinate_test_class R m n S W A phi psi chart C M cm dc dm Z cz.
have [F dg] := (@norm_class_firstP R V V NV NV GV GV W g).1 cg.
exists g,F; split=> //.
- apply: (@aer_coordinate_test_support R m n S W A phi psi chart M Z K).
  by move=> x _ out; rewrite /Z (@off x out) scale0r.
move=> y sy wy; pose x := phi y.
have ax := norm_coordinate_forward_range chart wy.
have [_ _ df] := aer_coordinate_gradient v.
have dfx := @norm_differential_restrict R E R^o N abs setT A f x _
  (fun _ _ => I) (interior x ax) (df x).
have dv := @norm_differential_constant R E E N N GN GN A x v (interior x ax).
have dz := @norm_differential_scalar_product R E E N N GN GN A f _ x _ _ dfx dv.
have inv : psi x = y := norm_coordinate_base_inverse chart sy wy.
have dgy : has_norm_differential NV NV W g (psi x) (F y).
  by rewrite inv; exact: norm_class_one_differential.
have formula := @aer_coordinate_test_divergence R m n S W A phi psi chart C M cm dc dm
  Z cz x (F y) _ surface ax dgy dz.
by rewrite inv simon_7_1_trace_scalar_vector_product linear0 mulr0 addr0 in formula.
Qed.
End CoordinateGradient.
