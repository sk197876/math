(** OpenAI (2026), Corollary 7.5, blueprint ce:constancy.
    Realise a coordinate test field by an ambient field on the chart. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CoordinateTest.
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

(** Source for [aer_chart_volume_positive]: blueprint
    lt:new-chart-volume. The differential is injective. *)
Lemma aer_chart_volume_positive x : A x -> 0 < a x.
Proof.
move=> ax.
have [inv _ _] := @aer_chart_tangent R m n S W A phi psi chart C M dc dm x ax.
exact: (euclidean_linear_jacobian_top_positive (M x)).2 (can_inj inv).
Qed.

(** Source for [aer_chart_volume_class]: blueprint
    lt:new-chart-volume, before the divergence identity. *)
Lemma aer_chart_volume_class : norm_class GN GA A a 1%N.
Proof.
apply: (@norm_class_compose_on R E H R^o N ON abs GN GO GA A _ M J 1 _
  cm (@aer_jacobian_factor_class R m n 1)).
by move=> x ax; apply/(euclidean_linear_jacobian_top_positive _).1; exact: aer_chart_volume_positive.
Qed.

Variable Y0 : E -> E.
Hypothesis cy : norm_class GN GN A Y0 1%N.
Local Notation u := (fun x => (a x)^-1 *: Y0 x).

(** Source for [aer_coordinate_test]: blueprint lt:new-chart-volume,
    field with prescribed weighted coefficients. *)
Definition aer_coordinate_test (y : V) := M (phi y) (u (phi y)).

(** Source for [aer_divided_class]: blueprint lt:new-chart-volume.
    Divide the coordinate field by the volume factor. *)
Lemma aer_divided_class : norm_class GN GN A u 1%N.
Proof.
have nz x (ax : A x) : a x != 0 := lt0r_neq0 (aer_chart_volume_positive ax).
have ci := @norm_class_compose_on R E R^o R^o N abs abs GN GA GA A _ a
  (fun t => t^-1) 1 nz aer_chart_volume_class (scalar_reciprocal_norm_class R 1).
exact (@norm_class_scalar_product R E E N N GN GN A _ _ 1 ci cy).
Qed.

(** Source for [aer_coordinate_test_class]: blueprint ce:constancy.
    The forward chart is defined on the ambient open set. *)
Theorem aer_coordinate_test_class : norm_class GV GV W aer_coordinate_test 1%N.
Proof.
have cf := norm_class_lower (leqnSn 1) (norm_coordinate_class_forward chart).
have into y (wy : W y) := norm_coordinate_forward_range chart wy.
have cu := @norm_class_compose_on R V E E NV N N GV GN GN W A phi u 1 into cf aer_divided_class.
have cl := @norm_class_compose_on R V E H NV N ON GV GN GO W A phi M 1 into cf cm.
exact: (@aer_class_apply R E V N NV GN GV ON GO (op m n) V NV GV W _ _ _ cl cu).
Qed.
(** Source for [aer_coordinate_test_tangent]: blueprint
    lt:new-chart-volume. The field takes values in the image of
    the differential of the parametrisation. *)
Lemma aer_coordinate_test_tangent x :
  A x -> norm_tangent_cone NV S (psi x) (aer_coordinate_test (psi x)).
Proof.
move=> ax.
have [_ _ image] := @aer_chart_tangent R m n S W A phi psi chart C M dc dm x ax.
rewrite /aer_coordinate_test (norm_coordinate_cancel chart ax) image.
by exists (u x).
Qed.
(** Source for [aer_coordinate_test_support]: blueprint ce:constancy.
    Only values on the surface enter the support condition. *)
Lemma aer_coordinate_test_support (K : set X) :
  (forall x, A x -> ~ K x -> Y0 x = 0) ->
  forall y, S y -> W y -> ~ (psi @` K) y -> aer_coordinate_test y = 0.
Proof.
move=> off y sy wy out.
have nk : ~ K (phi y).
  by move=> k; apply: out; exists (phi y)=> //; exact: (norm_coordinate_base_inverse chart sy wy).
rewrite /aer_coordinate_test (off _ (norm_coordinate_forward_range chart wy) nk) scaler0.
exact: (lin0 (hom_linear (M (phi y)))).
Qed.
(** Source for [aer_coordinate_test_divergence]: blueprint
    lt:new-chart-volume and ce:constancy. Use the trace formula in
    coordinates with coefficients Y divided by the volume factor. *)
Theorem aer_coordinate_test_divergence (x : E) (F : Hom V V) (D : Hom E E) :
  @is_euclidean_submanifold R n m 2 S -> A x ->
  has_norm_differential NV NV W aer_coordinate_test (psi x) F ->
  has_norm_differential N N A Y0 x D ->
  IP F (tau (psi x)) = tr D / a x.
Proof.
move=> surface ax df dy.
have laws := @aer_chart_tangent R m n S W A phi psi chart C M dc dm.
have into z (az : A z) := (norm_coordinate_backward_membership chart az).2.
have [Du smooth] := (@norm_class_firstP R E E N N GN GN A u).1 aer_divided_class.
have du := norm_class_one_differential smooth ax.
have [P field] := (@norm_class_firstP R E H N ON GN GO A M).1 cm.
have dp := norm_class_one_differential field ax.
have [L jac] := (@norm_class_firstP R H R^o ON abs GO GA [set Z : H | injective Z] J).1
  (@aer_jacobian_factor_class R m n 1).
have inj z (az : A z) : injective (M z).
  have [inv _ _] := @laws z az; exact: (can_inj inv).
have dj := norm_class_one_differential jac (inj x ax).
have dvol := @norm_differential_compose_on R E H R^o N ON abs GN GO GA A _ M J x _ _
  inj dp dj.
have [D' [dw trace]] := @simon_7_1_weighted_coordinate_differential R m A a u x _ _ dvol du.
have nz z (az : A z) := lt0r_neq0 (aer_chart_volume_positive az).
have same z (az : A z) : a z *: u z = Y0 z by rewrite scalerA mulfV ?scale1r //; exact: nz.
have eqn := norm_differential_unique GN GN dy (norm_differential_domain_agreement GN same dw).
rewrite eqn trace hom_compE.
have rep z (az : A z) : aer_coordinate_test (psi z) = M z (u z).
  by rewrite /aer_coordinate_test (norm_coordinate_cancel chart az).
have sym := @aer_second_symmetric R E V N NV GN GV ON (op m n) A psi M x _ dm dp.
have dtest := @simon_7_1_tangent_field_chart_differential R m n A W psi M aer_coordinate_test
  u x (P x) F (Du x) into rep (@dm x ax) dp df du (fun v t => sym t v).
have [inv _ image] := @laws x ax.
have sy := (norm_coordinate_backward_membership chart ax).1.
pose T := aer_tangent_plane surface sy.
have proj v : (set_val T : Hom V V) (M x v) = M x v.
  apply: (height_projector_fixed surface sy); rewrite image; by exists v.
rewrite (@aer_chart_weighted_trace R m n T (M x) (C (psi x)) proj inv (Du x) F
  (P x (u x)) _ dj dtest).
by rewrite mulfK //; exact: nz.
Qed.
End CoordinateTest.
