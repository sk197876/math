(** OpenAI (2026), Proposition 7.4. Tangential component of the second derivative of the parametrisation *)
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
From OpenAI2026aer Require Import InwardChristoffel.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardChristoffelChart.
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

Variables (S W : set Y) (A : set X) (phi : V -> E) (psi : E -> V) (j : nat).
Hypotheses (chart : is_norm_coordinate_system GV GN S W A phi psi j.+2)
  (zero : A 0) (high : @is_euclidean_submanifold R n m j.+2 S).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation Q := (fun x => tau (psi x)).
Local Notation surface := (@critical_submanifold_lower_class R n m j.+2 2 S
  (leq0n j) high).


(** Source for [aer_inward_christoffel_chart]: blueprint ce:weights.
    Restrict the projection field to the chart, then use the
    inverse of the differential on the tangent plane. *)
Theorem aer_inward_christoffel_chart :
  exists (U : set X) (M : E -> H) (D : E -> Hom E H) (h : E -> Z),
    [ /\ U 0, U `<=` A, (forall x, U x -> norm_domain_interior N U x), norm_class GN gz U h j &
      [ /\ (forall x, A x -> has_norm_differential N NV A psi x (M x)),
        (forall x, U x -> has_norm_differential N ON U M x (D x)) &
        forall x, U x -> forall u v,
          M x (A1 (A0 (h x) u) v) = Q x (D x u v) ] ].
Proof.
have cf := norm_coordinate_class_forward chart.
have cp := norm_coordinate_class_backward chart.
have [C [cc dc]] := @aer_derivative_field R V E NV N GV GN OI GI (op n m)
  W phi j.+1 cf.
have [M [cm dm]] := @aer_derivative_field R E V N NV GN GV ON GO (op m n)
  A psi j.+1 cp.
have into x (ax : A x) := norm_coordinate_backward_membership chart ax.
have [W1 [T [wy [ct agree]]]] := @aer_tangent_projector_class R n m j S high
  (psi 0) (into _ zero).1.
pose U := [set x : E | A x /\ W1 (psi x)].
have sub : U `<=` A by move=> x [ax _].
have low := norm_class_lower (leqnSn j.+1) cp.
have ct0 := norm_class_composition low ct.
have cq : norm_class GN G1 U Q j.+1.
  apply: (norm_class_domain_agreement _ ct0)=> x ux.
  exact (esym (agree _ (into _ ux.1).1 ux.2).2).
have o x (ux : U x) := (norm_class_continuous cq ux).1.
have ck := @norm_class_compose_on R E V (Hom V E) N NV OI GN GV GI A W psi C j.+1
  (fun x ax => (into _ ax).2) low cc.
have bb : norm_bounded_bilinear OI OV OI (@hom_comp R V V E).
  split; first exact (@hom_comp_bilinear R V V E).
  exists 1; split; first exact: ler01.
  by move=> g f; rewrite mul1r; exact: aer_inward_operator_composition.
pose L := fun x => hom_comp (C (psi x)) (Q x).
have cl := @norm_class_bilinear R E (Hom V E) H1 (Hom V E) N OI OV OI GN GI G1 GI
  U (fun x => C (psi x)) Q (@hom_comp R V V E) j.+1 bb
  (norm_class_open_restriction sub o ck) cq.
have [h [D [ch dd formula]]] := @aer_inward_christoffel R m n U j M L
  (norm_class_open_restriction sub o cm) (norm_class_lower (leqnSn j) cl).
have hit : U 0 := conj zero wy.
exists U,M,D,h; split=> //.
split=> // x ux u v.
rewrite formula /L hom_compE.
have ax := sub _ ux.
have [sy py] := into _ ax.
have d : has_norm_differential N NV A psi (phi (psi x)) (M x).
  by rewrite (norm_coordinate_cancel chart ax); exact (dm x ax).
have [_ [fixv _]] := norm_coordinate_tangent_inverse chart sy py (dc _ py) d.
exact (fixv _ (aer_tangent_range surface _ sy)).
Qed.
End InwardChristoffelChart.
