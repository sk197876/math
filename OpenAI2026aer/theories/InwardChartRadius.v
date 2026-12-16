(** OpenAI (2026), Lemma 8.1. The radial direction in a normal coordinate chart. *)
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
  FieldLocalisation CoordinateGradient TangentTensor BaseDistance RadiusSquare InwardDecomposition.
From MK2 Require Import HeightProjectorPairings.
From Federer Require Import NormMetric NormRegularityLocal
  NormClassOneRestriction NormClassOneActualField InnerNormInequalities NormCompactFunctionBound
  NormBoundedLinearTopology EuclideanDistributionMeasureContext.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardChartRadius.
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
Local Notation j := (fun x => J (M x)).
Local Notation T := (@aer_coordinate_test R m n phi M (fun x => x)).
Local Notation H0 := (Hom E R^o).
Local Notation H1 := (Hom V V).
Local Notation Id := (hom_of_linear (linear_id E)).
Local Notation Tan y := (norm_tangent_cone NV S y).
Variables (U : set Y) (s rho : V -> R) (u : V -> V).
Hypothesis dist : @aer_base_distance R n U m S W s rho u.
Local Notation B0 := (@euclidean_inner_product R m).
Local Notation frac := (@aer_inward_fraction R m).

(** Source for [aer_inward_normal]: blueprint in:collar.
    In geodesic normal coordinates the distance from the centre
    is the norm of the coordinate vector. Along a radial segment
    parametrised by distance the speed is one. Only the upper
    bound on the speed is needed. *)
Record aer_inward_normal : Prop := {
  (** Source for [aer_inward_chart_distance]: blueprint in:collar. *)
  aer_inward_chart_distance : forall x, A x -> rho (psi x) = N x;
  (** Source for [aer_inward_chart_speed]: blueprint in:collar. *)
  aer_inward_chart_speed : forall x (D : H), A x ->
    has_norm_differential N NV A psi x D -> NV (D x) <= N x
}.

Hypothesis normal : aer_inward_normal.

(** Source for [aer_inward_chart_square]: blueprint in:collar.
    The squared distance has its usual expression in coordinates. *)
Lemma aer_inward_chart_square x : A x -> s (psi x) = N x^+2.
Proof.
move=> ax.
have [sy wy] := norm_coordinate_backward_membership chart ax.
by rewrite (aer_distance_square dist sy wy) (aer_inward_chart_distance normal ax).
Qed.

(** Source for [aer_inward_chart_pair]: blueprint eq:in:radialfield.
    Differentiate the squared distance in the chart. *)
Lemma aer_inward_chart_pair x v :
  A x -> B0 x v = N x*B (u (psi x)) (M x v).
Proof.
move=> ax.
have [sy wy] := norm_coordinate_backward_membership chart ax.
have into z (az : A z) := (norm_coordinate_backward_membership chart az).2.
have [L [dl rule]] := aer_distance_differential dist.
have comp := @norm_differential_compose_on R E V R^o N NV abs GN GV GA A W
  psi s x (M x) (L (psi x)) into (@dm x ax) (norm_class_one_differential dl wy).
have [_ radial] := @aer_radius_square_smooth R m 0.
have [P [dp eval]] := radial x.
have df := norm_differential_restrict (fun y (_ : A y) => I)
  (norm_differential_interior comp) dp.
have same y (ay : A y) : N (y-0)^+2 = s (psi y).
  by rewrite subr0 (aer_inward_chart_square ay).
have rel := @norm_differential_domain_agreement R E R^o N abs GN A
  (fun y => N (y-0)^+2) (fun y => s (psi y)) x P same df.
have eqn := norm_differential_unique GN GA rel comp.
have [_ _ image] := @aer_chart_tangent R m n S W A phi psi chart C M dc dm x ax.
have tang : Tan (psi x) (M x v) by rewrite image; exists v.
have value := eval v.
rewrite eqn hom_compE (rule _ _ sy wy tang) (aer_inward_chart_distance normal ax)
  subr0 -mulrA in value.
by lra.
Qed.

(** Source for [aer_inward_chart_radial]: blueprint eq:in:radialfield.
    Equality in the radial speed bound identifies the vector
    itself, including its sign. *)
Lemma aer_inward_chart_radial x :
  A x -> M x x = N x *: u (psi x).
Proof.
move=> ax.
have [sy wy] := norm_coordinate_backward_membership chart ax.
have le := aer_inward_chart_speed normal ax (@dm x ax).
case: (aer_distance_unit dist sy wy)=> [[zero nil]|[_ unit]].
- rewrite (aer_inward_chart_distance normal ax) in zero.
  rewrite nil scaler0; apply/eqP; rewrite -(inner_norm_eq0 hB) eq_le inner_norm_nonnegative andbT.
  by rewrite -zero.
have pair := @aer_inward_chart_pair x x ax.
rewrite -(inner_norm_sqr hA) in pair.
have len := lerXn2r 2 (inner_norm_nonnegative hB _) (inner_norm_nonnegative hA _) le.
pose z := M x x - N x *: u (psi x).
have same : NV z^+2 = NV (M x x)^+2 - N x^+2.
  rewrite !inner_norm_sqr /z (bilBl (inner_bilinear hB)) !(bilBr (inner_bilinear hB))
    (inner_scale_square hB) (inner_scalel hB) (inner_scaler hB)
    (inner_symmetric hB (M x x) (u (psi x))) -(inner_norm_sqr hB (u (psi x)))
    unit expr1n mulr1 -(inner_norm_sqr hA).
  rewrite -pair; ring.
have neg : NV z^+2 <= 0 by rewrite same subr_le0.
have nil : NV z = 0 by rewrite expr2 in neg; nra.
by apply/eqP; rewrite -subr_eq0 -(inner_norm_eq0 hB) nil eqxx.
Qed.

(** Source for [aer_inward_chart_direction]: blueprint eq:in:radialfield.
    The auxiliary coordinate field is the radial vector divided
    by the volume density in normal coordinates. *)
Lemma aer_inward_chart_direction x :
  A x -> T (psi x) = (N x / j x) *: u (psi x).
Proof.
move=> ax.
by rewrite /aer_coordinate_test (norm_coordinate_cancel chart ax)
  (linZ (hom_linear _)) (aer_inward_chart_radial ax) scalerA mulrC.
Qed.

Hypothesis surface : @is_euclidean_submanifold R n m 2 S.

(** Source for [aer_inward_chart_principal]: blueprint eq:in:radialfield.
    The volume factor in the source cancels its reciprocal in
    the coordinate field. The derivative left over is the
    prescribed rank one operator. *)
Lemma aer_inward_chart_principal (x : E) (v : V) (a b : R) :
  A x ->
  (frac x (C (psi x) (tau (psi x) v)) * (j x*a*b)) *: T (psi x) =
    (a*b*B (u (psi x)) v) *: u (psi x).
Proof.
move=> ax.
have [sy wy] := norm_coordinate_backward_membership chart ax.
rewrite (aer_inward_chart_direction ax) scalerA.
case: (aer_distance_unit dist sy wy)=> [[_ nil]|[pos _]].
- by rewrite nil !scaler0.
rewrite (aer_inward_chart_distance normal ax) in pos.
have [_ inv _] := @aer_chart_tangent R m n S W A phi psi chart C M dc dm x ax.
pose w := C (psi x) (tau (psi x) v).
have pair : B0 x w = N x * B (u (psi x)) v.
  rewrite (@aer_inward_chart_pair x w ax) /w (inv _ (aer_tangent_range surface v sy)).
  by rewrite -(@mk2_4_2_tangent_projector_self_adjoint R n m S _ surface sy)
    (aer_distance_tangent dist sy wy).
have eqn := aer_inward_fraction_radial pos pair.
have jp := @aer_chart_volume_positive R m n S W A phi psi chart C M dc dm x ax.
have value : frac x w * (j x*a*b) * (N x/j x) =
    a*b*(frac x w * N x)*(j x*(j x)^-1) by ring.
by rewrite value eqn (mulfV (lt0r_neq0 jp)) mulr1.
Qed.
End InwardChartRadius.
