(** OpenAI (2026), Proposition 7.4. The coefficients of the geodesic equation *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardChristoffel.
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

Local Notation F := (Hom E E).
Local Notation OF := (@euclidean_operator_norm R m m).
Local Notation GF := (@euclidean_operator_norm_is_norm R m m).
Local Notation Z := (@ContinuousMultilinear.space R 1%N E F N OF GN GF).
Local Notation NZ := (@ContinuousMultilinear.norm R 1%N E F N OF GN GF).
Local Notation ez := (@ContinuousMultilinear.evaluation R 1%N E F N OF GN GF).
Local Notation hz := (@ContinuousMultilinear.laws R 1%N E F N OF GN GF).
Local Notation gz := (continuous_multilinear_norm_is_norm GF hz).
Local Notation A0 := (fun z : Z => fun v : E => continuous_multilinear_one_evaluation hz z v).
Local Notation A1 := (fun L : F => fun v : E => L v).


(** Source for [aer_inward_christoffel_action]: blueprint ce:weights.
    We represent the coefficients by a one-linear map with
    values in the space of endomorphisms. Both evaluations
    are bounded bilinear maps. *)
Lemma aer_inward_christoffel_action :
  norm_bounded_bilinear NZ N OF A0 /\ norm_bounded_bilinear OF N N A1.
Proof.
split; last exact (@aer_evaluation_bound R E E N N OF (op m m)).
split.
- split; last by move=> z; exact (hom_linear (continuous_multilinear_one_evaluation hz z)).
  move=> v a z w.
  change (ez [ffun _ => v] (a *: z + w) = a *: ez [ffun _ => v] z + ez [ffun _ => v] w).
  exact (hom_linear (ez [ffun _ => v]) _ _ _).
exists 1; split; first exact: ler01.
move=> z v; rewrite mul1r.
exact (norm_operator_bound (continuous_multilinear_one_norm_laws hz z) v).
Qed.

Variables (A : set X) (j : nat) (M : E -> H) (L : E -> Hom V E).
Hypotheses (cm : norm_class GN GO A M j.+1) (cl : norm_class GN GI A L j).

(** Source for [aer_inward_christoffel]: blueprint ce:weights.
    Apply the linear map L to the derivative of the first
    derivative field M. In the application L first projects
    onto the tangent plane and then applies the differential
    of the coordinate map. *)
Theorem aer_inward_christoffel :
  exists (h : E -> Z) (D : E -> Hom E H),
    [ /\ norm_class GN gz A h j,
      (forall x, A x -> has_norm_differential N ON A M x (D x)) &
      forall x u v, A1 (A0 (h x) u) v = L x (D x u v) ].
Proof.
pose U := @ContinuousMultilinear.space R 1%N E H N ON GN GO.
pose e := @ContinuousMultilinear.evaluation R 1%N E H N ON GN GO.
pose NU := @ContinuousMultilinear.norm R 1%N E H N ON GN GO.
pose law := @ContinuousMultilinear.laws R 1%N E H N ON GN GO.
pose gu := continuous_multilinear_norm_is_norm GO law.
have [P [cp dp]] := @norm_class_derivative_field R E H N ON GN GO A M j cm.
pose C := fun (f : H) (g : Hom V E) => hom_comp g f.
have bound : norm_bounded_bilinear ON OI OF C.
  apply: norm_bounded_bilinear_flip.
  split; first exact (@hom_comp_bilinear R E V E).
  exists 1; split; first exact: ler01.
  move=> g f; rewrite mul1r; exact (@aer_inward_operator_composition R m n m g f).
have [J0 [bj val]] :=
  @continuous_multilinear_bilinear_first_lift R 1%N E H (Hom V E) F U Z
    N ON OI OF GI e NU ez NZ law hz C bound.
exists (fun x => J0 (P x) (L x)), (fun x => continuous_multilinear_one_evaluation law (P x)).
split.
- exact (@norm_class_bilinear R E U (Hom V E) Z N NU OI NZ GN gu GI gz A P L J0 j bj cp cl).
- exact dp.
move=> x u v.
change (ez [ffun _ => u] (J0 (P x) (L x)) v = L x (e [ffun _ => u] (P x) v)).
by rewrite val.
Qed.
End InwardChristoffel.
