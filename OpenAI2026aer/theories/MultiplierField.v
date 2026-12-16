(** OpenAI (2026), Lemma 2.7. Retain the value of the
    horizontal field on the image of the support ball. *)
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

From OpenAI2026aer Require Import CoordinateTest.

From Federer Require Import InnerNormInequalities NormDifferentialLocal NormDifferentialDirectional.
From CalderonZygmund1952 Require Import CompactPartial.
From OpenAI2026aer Require Import PotentialProfile ScalarFrame TestDirection.

From Federer Require Import HomSpaceTopology.
From Allard Require Import AllardProjectionGapDecomposition.
From OpenAI2026aer Require Import TangentTensor VariationContinuity ScalarColumnBound.

From Federer Require Import EuclideanClosedBallCompact MetricClosedBalls.
From CalderonZygmund1952 Require Import PartialProducts.
From OpenAI2026aer Require Import ScalarHorizontal CoordinateGradient FieldLocalisation ChartLocal.

From OpenAI2026aer Require Import ScalarField ChartPullback ScalarTrace
  ScalarMetric ScalarFactors.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultiplierField.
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
Local Notation tr := (@trace_Hom R (euclidean_two_nonzero R) E _
  (@coordinate_basis R m) (@coordinate_basisP R m)).
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).

Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation a := (fun x => J (M x)).
Local Notation outer := [set x : X | N x < 4].
Local Notation e := (@coordinate_basis R m).
Variables (L s H0 : R) (p : E -> R) (u : 'I_m -> E -> R).
Hypotheses (ln : 0 <= L) (size : aer_scalar_frame_bounds A M L)
  (test : aer_bounded_test p u s H0).
Variable i : 'I_m.
Local Notation col := (aer_scalar_column M i).
Local Notation Y0 := (fun x => p x *: e i).
Local Notation g := (@aer_coordinate_test R m n phi M Y0).
Local Notation bound := ((m%:R+1)*L*H0).
Hypothesis surface : @is_euclidean_submanifold R n m 2 S.
Local Notation opV := (@euclidean_operator_norm R n n).
Local Notation G0 := (@aer_horizontal_test R n m S).
Hypotheses (ow : open W) (oa : outer `<=` A) (small : s < 4).
Local Notation K := (@metric_closed_ball R X 0 s).
Local Notation K0 := (psi @` K).
Local Notation Tan y := (norm_tangent_cone NV S y).
Variable Q : set X.
Hypotheses (qa : Q `<=` A) (oq : outer `<=` Q).
Local Notation D0 := (psi @` Q).
Local Notation b := (fun x => u i x / a x).
Local Notation lifted := (aer_chart_lift phi psi Q (fun x => b x)).

(** Source for [aer_multiplier_field]: blueprint lt:config,
    eq:lt:multiplier-oscillation. In the localisation of the
    coordinate field of Lemma 2.5 keep the formula for the
    field itself along with its trace. *)
Theorem aer_multiplier_field :
  exists (v : V -> V) (D : V -> Hom V V),
    [ /\ is_norm_class_one_field NV NV setT v D,
      forall y, S y -> ~ K0 y -> v y = 0,
      forall y, S y -> Tan y (v y),
      forall y, K0 y -> NV (v y) <= bound /\ opV (G0 D y) <= bound &
      (forall x, K x -> v (psi x) = p x *: col x) /\
        forall y, S y -> IP (D y) (tau y) = lifted y ].
Proof.
have ka := subset_trans (aer_scalar_test_inside small) oa.
have ck := @euclidean_closed_metric_ball_compact R m 0 s.
have cb := aer_chart_compact_image chart ck ka.
have bw : K0 `<=` W.
  by move=> _ [x kx <-]; exact (norm_coordinate_backward_membership chart (ka x kx)).2.
have cg := aer_coordinate_test_class chart cm dc dm (aer_scalar_test_class cm test i).
have [F field] := (@norm_class_firstP R V V NV NV GV GV W g).1 cg.
have off : forall y, S y -> W y -> ~ K0 y -> g y = 0.
  apply: (@aer_coordinate_test_support R m n S W A phi psi chart M Y0 K).
  by move=> x _ nx; rewrite (aer_scalar_test_outside test i nx).1 scale0r.
have [v [D [dv agree zero]]] := aer_field_localisation ow cb bw field off.
exists v,D; split=> //.
- move=> y sy; case: (pselect (K0 y))=> ky.
  + rewrite (agree y ky).1; move: ky=> [x kx <-].
    exact (aer_coordinate_test_tangent chart dc dm Y0 (ka x kx)).
  rewrite (zero y sy ky).
  have z := aer_tangent_range surface (0 : V) sy.
  by rewrite (lin0 (hom_linear (tau y))) in z.
- move=> y ky; have [eq ed] := agree y ky.
  rewrite eq /aer_horizontal_test ed.
  move: ky=> [x kx <-].
  have ax := ka _ kx; have ux := @aer_scalar_test_inside R m s small _ kx.
  have wy := (norm_coordinate_backward_membership chart ax).2.
  split; first exact (aer_scalar_field_norm chart ln size test i ax ux).
  exact (@aer_scalar_horizontal R m n S W A phi psi chart C M cm dc dm
    L s H0 p u ln size test i surface x F ax ux (norm_class_one_differential field wy)).
split.
- move=> x kx; have ky : K0 (psi x) by exists x.
  by rewrite (agree _ ky).1 (aer_scalar_column_product chart M i p (ka x kx)).
apply: (aer_scalar_lifted_trace chart test surface small qa oq dv zero).
move=> x kx.
have ky : K0 (psi x) by exists x.
by rewrite (agree _ ky).2; exact (aer_scalar_test_trace chart cm dc dm test surface field (ka x kx)).
Qed.
End MultiplierField.
