(** OpenAI (2026), Lemma 8.1. The quadratic error in the horizontal derivative. *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardSecondHorizontal.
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
Variables (S W : set Y) (A : set X) (phi : V -> E) (psi : E -> V).
Hypotheses (chart : is_norm_coordinate_system GV GN S W A phi psi 2%N)
  (zero : A 0) (high : @is_euclidean_submanifold R n m 3 S)
  (reg : norm_class GN GV A psi 4%N).
Variables (U : set Y) (s rho : V -> R) (u : V -> V).
Hypotheses (dist : @aer_base_distance R n U m S W s rho u)
  (normal : @aer_inward_normal R m n A psi rho).
Variables (Z : V -> V) (DZ : V -> H1).
Hypotheses (field : is_norm_class_one_field NV NV setT Z DZ)
  (rad : forall y, S y -> W y -> Z y = rho y *: u y).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation G := (@aer_horizontal_test R n m S DZ).
Local Notation surface := (@critical_submanifold_lower_class R n m 3 2 S isT high).
Local Notation Q := (fun x => tau (psi x)).
Local Notation err := (fun x => G (psi x)-Q x).
Local Notation quad := (@aer_inward_quadratic R E H1 N OV).


(** Source for [aer_inward_second_identity]: blueprint in:collar
    and eq:in:horizontalidentity. In coordinates the radial
    field is the derivative of the chart applied to the
    parameter vector. Subtract the tangent projector after
    differentiating this identity. *)
Lemma aer_inward_second_identity (C : V -> Hom V E) (M P : E -> H) :
  (forall y, W y -> has_norm_differential NV N W phi y (C y)) ->
  (forall x, A x -> has_norm_differential N NV A psi x (M x)) ->
  (forall x, A x -> has_norm_differential N NV A (fun t => M t t) x (P x+M x)) ->
  forall x, A x ->
    err x = hom_comp (hom_comp (Q x) (P x)) (hom_comp (C (psi x)) (Q x)).
Proof.
move=> dc dm dp x ax.
have [sy _] := norm_coordinate_backward_membership chart ax.
have same y (ay : A y) : M y y = Z (psi y).
  have [sz wz] := norm_coordinate_backward_membership chart ay.
  by rewrite (@rad _ sz wz) (aer_inward_chart_distance normal ay)
    (aer_inward_chart_radial chart dc dm dist normal ay).
have eqn := @norm_differential_domain_agreement R E V N NV GN A
  (fun t => M t t) (fun t => Z (psi t)) x (P x+M x) same (dp _ ax).
have dz := @norm_differential_compose_on R E V V N NV NV GN GV GV A setT psi Z
  x (M x) (DZ (psi x)) (fun _ _ => I) (dm _ ax) (norm_class_one_differential field I).
have agree := norm_differential_unique GN GV dz eqn.
have [_ inv _] := @aer_chart_tangent R m n S W A phi psi chart C M dc dm x ax.
have proj := @allard_finite_tangent_projector_rank R n m S 2%N _ isT surface sy.
have [idemp _ _] := proj.
apply: hom_ext=> v.
pose w := C (psi x) (Q x v).
have lift : M x w = Q x v := inv _ (aer_tangent_range surface v sy).
have rule := congr1 (fun T : H => T w) agree.
rewrite hom_compE hom_addE lift in rule.
by rewrite (linB (hom_eval_linear _)) /aer_horizontal_test !hom_compE rule
  (linD (hom_linear _)) -[Q x (Q x v)]hom_compE idemp addrK.
Qed.

(** Source for [aer_inward_second_horizontal]: blueprint in:collar.
    Restrict the ambient tangent projector to the original
    chart. Only the tangent projector and the radial
    acceleration need two derivatives. *)
Theorem aer_inward_second_horizontal :
  exists (D : set X) (F : E -> H1), [ /\ D 0, D `<=` A, quad D F &
    forall x, D x -> F x = err x ].
Proof.
have [C [M0 [cc _ dc _]]] := aer_chart_derivatives chart.
have [M [cm dm]] := @aer_derivative_field R E V N NV GN GV ON GO (op m n)
  A psi 3 reg.
have cm1 := norm_class_lower (isT : (1 <= 3)%N) cm.
have [P [L [cp nil dl dp rule]]] := @aer_inward_acceleration R m n A psi M zero cm dm.
have orth := @aer_inward_gauss_normal R m n S W A phi psi chart C M cm1 dc dm U s rho u
  dist normal zero L dl surface.
have into x (ax : A x) := norm_coordinate_backward_membership chart ax.
have [W1 [T [wy [ct agree]]]] := @aer_tangent_projector_class R n m 1 S high
  (psi 0) (into _ zero).1.
pose D := [set x : E | A x /\ W1 (psi x)].
have dz : D 0 := conj zero wy.
have sub : D `<=` A by move=> x [ax _].
have reg0 := norm_coordinate_class_backward chart.
have ct0 := norm_class_composition reg0 ct.
have cq : norm_class GN G1 D Q 2%N.
  apply: (norm_class_domain_agreement _ ct0)=> x dx.
  exact (esym (agree _ (into _ dx.1).1 dx.2).2).
have int x (dx : D x) := (norm_class_continuous cq dx).1.
have cp0 := norm_class_open_restriction sub int cp.
have dp0 := norm_differential_restrict sub (int _ dz) dp.
have ck := @norm_class_compose_on R E V (Hom V E) N NV OI GN GV GI A W psi C 1
  (fun x ax => (into _ ax).2) (norm_class_lower (leqnSn 1) reg0) cc.
have ck0 := norm_class_open_restriction sub int ck.
have bound := @aer_inward_second_pullback R m n D P L Q dz cp0 cq nil dp0 orth _ ck0.
exists D,(fun x => hom_comp (hom_comp (Q x) (P x)) (hom_comp (C (psi x)) (Q x))).
split=> // x dx; exact (esym (@aer_inward_second_identity C M P dc dm rule x dx.1)).
Qed.
End InwardSecondHorizontal.
