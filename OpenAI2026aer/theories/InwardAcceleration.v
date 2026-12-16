(** OpenAI (2026), Lemma 8.1. The derivative of the radial field in coordinates. *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardAcceleration.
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
Variables (A : set X) (psi : E -> V) (M : E -> H).
Hypotheses (origin : A 0) (reg : norm_class GN GO A M 3%N)
  (dm : forall x, A x -> has_norm_differential N NV A psi x (M x)).
Local Notation Id := (hom_of_linear (linear_id E)).
Local Notation rad := (fun x => M x x).


(** Source for [aer_inward_acceleration_at_zero]: blueprint in:collar.
    Evaluate the second derivative on a fixed vector before
    differentiating in the radial argument. *)
Lemma aer_inward_acceleration_at_zero (D : E -> Hom E H) (P : E -> H) (L : Hom E H) :
  (forall x, A x -> has_norm_differential N ON A M x (D x)) ->
  (forall x, A x -> forall v, P x v = D x v x) ->
  has_norm_differential N ON A P 0 L -> L = D 0.
Proof.
move=> diff value dp.
have int x (ax : A x) := norm_differential_interior (diff _ ax).
have bd : norm_bounded_linear N N Id by exists 1; split; [exact: ler01|move=> v; rewrite mul1r].
have di := norm_differential_linear GN GN (int _ origin) bd.
apply: hom_ext=> v; apply: hom_ext=> w.
have fixed := @aer_class_apply R E V N NV GN GV ON GO (op m n)
  E N GN A M (fun _ => w) 3 reg (norm_class_constant GN GN w 3 int).
have [Q [cq dq]] := @aer_derivative_field R E V N NV GN GV ON GO (op m n) A _ 2 fixed.
have eval x (ax : A x) u : Q x u = D x u w.
  have [B0 [db ev]] := @aer_fixed_differential R E V N NV GN GV ON GO (op m n)
    E N GN A M x (D x) w (diff _ ax).
  by rewrite (norm_differential_unique GN GV (dq _ ax) db) ev.
have [G dg] := (@norm_class_firstP R E H N ON GN GO A Q).1 (norm_class_lower (leqnSn 1) cq).
have [F [df formula]] := @aer_apply_differential R E V N NV GN GV ON GO (op m n)
  E N GN A Q (fun x => x) 0 (G 0) Id (norm_class_one_differential dg origin) di.
have same x (ax : A x) : Q x x = P x w.
  rewrite (eval x ax) (value _ ax).
  exact (@aer_second_symmetric R E V N NV GN GV ON (op m n) A psi M x _ dm (diff _ ax) w x).
have actual := @norm_differential_domain_agreement R E V N NV GN A
  (fun x => Q x x) (fun x => P x w) 0 F same df.
have [B0 [db ev]] := @aer_fixed_differential R E V N NV GN GV ON GO (op m n)
  E N GN A P 0 L w dp.
rewrite -ev (norm_differential_unique GN GV db actual) formula (lin0 (hom_linear _)) add0r.
exact (eval 0 origin v).
Qed.

(** Source for [aer_inward_acceleration]: blueprint eq:in:horizontalidentity.
    The derivative of the radial field is the sum of the chart
    derivative and the second derivative applied to the radius
    vector. At zero the second summand vanishes and its derivative
    is precisely the second derivative of the chart. *)
Theorem aer_inward_acceleration :
  exists (P : E -> H) (D : Hom E H),
    [ /\ norm_class GN GO A P 2%N, P 0 = 0,
      has_norm_differential N ON A M 0 D,
      has_norm_differential N ON A P 0 D &
      forall x, A x -> has_norm_differential N NV A rad x (P x+M x) ].
Proof.
have int x (ax : A x) := norm_differential_interior (@dm x ax).
have bd : norm_bounded_linear N N Id by exists 1; split; [exact: ler01|move=> v; rewrite mul1r].
have idc := @norm_class_linear R E E N N GN GN A Id 3 int bd.
have smooth := @aer_class_apply R E V N NV GN GV ON GO (op m n)
  E N GN A M (fun x => x) 3 reg idc.
have [Q [cq dq]] := @aer_derivative_field R E V N NV GN GV ON GO (op m n) A rad 2 smooth.
pose P := fun x => Q x-M x.
have cm := norm_class_lower (leqnSn 2) reg.
have cp := norm_class_subtract cq cm.
have [D field] := (@norm_class_firstP R E H N ON GN GO A M).1 (norm_class_lower (leqnSn 1) cm).
have diff x (ax : A x) := norm_class_one_differential field ax.
have value x (ax : A x) v : P x v = D x v x.
  have [F [df formula]] := @aer_apply_differential R E V N NV GN GV ON GO (op m n)
    E N GN A M (fun x => x) x (D x) Id (diff _ ax)
    (norm_differential_linear GN GN (int _ ax) bd).
  by rewrite /P (linB (hom_eval_linear _)) (norm_differential_unique GN GV (dq _ ax) df)
    formula hom_of_linearE addrK.
have [DP dp] := (@norm_class_firstP R E H N ON GN GO A P).1 (norm_class_lower (leqnSn 1) cp).
have eqn := @aer_inward_acceleration_at_zero D P (DP 0) diff value
  (norm_class_one_differential dp origin).
exists P,(D 0); split=> //.
- by apply: hom_ext=> v; rewrite (value _ origin) (lin0 (hom_linear _)) (lin0 (hom_eval_linear _)).
- exact (diff _ origin).
- by rewrite -eqn; exact (norm_class_one_differential dp origin).
by move=> x ax; rewrite /P subrK; exact (dq _ ax).
Qed.
End InwardAcceleration.
