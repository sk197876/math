(** OpenAI (2026), Lemma 2.5. The coordinate vector fields
    divided by the volume factor. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScalarFrame.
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

(** Source for [aer_scalar_column]: blueprint lt:new-chart-volume.
    Take a constant coordinate vector for the coefficient field. *)
Definition aer_scalar_column (i : 'I_m) (x : E) := (a x)^-1 *: M x (e i).

(** Source for [aer_scalar_column_class]: blueprint lt:new-chart-volume.
    The class of this field is one less than the class of the chart. *)
Lemma aer_scalar_column_class i :
  norm_class GN GV A (aer_scalar_column i) 1%N.
Proof.
have interior x (ax : A x) := (norm_class_continuous cm ax).1.
have ce := @norm_class_constant R E E N N GN GN A (e i) 1 interior.
have cv := @aer_divided_class R m n S W A phi psi chart C M cm dc dm (fun _ => e i) ce.
have cl := @aer_class_apply R E V N NV GN GV ON GO (op m n) E N GN A _ _ _ cm cv.
have eq : aer_scalar_column i = (fun x => M x ((a x)^-1 *: e i)).
  by apply: funext=> x; rewrite -(hom_as_linearE (M x)) linearZ.
by rewrite eq.
Qed.

(** Source for [aer_scalar_frame_bounds]: blueprint lt:scalar.
    Measure derivatives on the parameter domain in the metric
    induced by the chart. The middle inequality is used when
    the derivative falls on the scalar test. *)
Definition aer_scalar_frame_bounds (L : R) :=
  forall (i : 'I_m) x, A x -> outer x ->
    [ /\ NV (aer_scalar_column i x) <= L,
      forall v, N v * NV (aer_scalar_column i x) <= L * NV (M x v) &
      forall D, has_norm_differential N NV A (aer_scalar_column i) x D ->
        forall v, NV (D v) <= L * NV (M x v) ].

(** Source for [aer_scalar_column_product]: blueprint lt:scalar.
    The coordinate test with a single nonzero component is
    the product of that component and the corresponding column. *)
Lemma aer_scalar_column_product (i : 'I_m) (g : E -> R) x :
  A x -> @aer_coordinate_test R m n phi M (fun u => g u *: e i) (psi x) =
    g x *: aer_scalar_column i x.
Proof.
move=> ax; rewrite /aer_coordinate_test (norm_coordinate_cancel chart ax)
  /aer_scalar_column -(hom_as_linearE (M x)) !linearZ /=.
by rewrite !scalerA mulrC.
Qed.
End ScalarFrame.
