(** OpenAI (2026), Lemma 8.1. The squared distance in a geodesic chart. *)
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

From Federer Require Import NormBoundedBilinearUP NormDifferentialBilinearProduct.
From MK2 Require Import HeightProjectorPairings.
From OpenAI2026aer Require Import NearestTube.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardDistance.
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
Hypotheses (dc : forall y, W y -> has_norm_differential NV N W phi y (C y))
  (dm : forall x, A x -> has_norm_differential N NV A psi x (M x)).
Local Notation B0 := (@euclidean_inner_product R m).
Local Notation rho := (fun y => N (phi y)).
Local Notation s := (fun y => (rho y)^+2).
Local Notation g := (fun y => M (phi y) (phi y)).
Local Notation u := (fun y => (rho y)^-1 *: g y).
Local Notation Tan := (norm_tangent_cone NV S).
Hypothesis gauss : forall x, A x -> forall v, B (M x x) (M x v) = B0 x v.


(** Source for [aer_inward_geodesic_speed]: blueprint in:collar.
    Apply Gauss' lemma to the radial vector. *)
Lemma aer_inward_geodesic_speed x :
  A x -> NV (M x x) = N x.
Proof.
move=> ax; apply: inner_norm_value; first exact: inner_norm_nonnegative.
by rewrite (gauss ax) inner_norm_sqr.
Qed.

(** Source for [aer_inward_geodesic_chart]: blueprint in:collar.
    The distance and radial speed conditions follow from the
    same identity. *)
Lemma aer_inward_geodesic_chart :
  @aer_inward_normal R m n A psi rho.
Proof.
split.
- by move=> x ax; rewrite (norm_coordinate_cancel chart ax).
move=> x D ax d.
by rewrite (norm_differential_unique GN GV d (@dm _ ax))
  (aer_inward_geodesic_speed ax).
Qed.

(** Source for [aer_inward_geodesic_vector]: blueprint eq:in:radialfield.
    The vector field vanishes at the origin. *)
Lemma aer_inward_geodesic_vector y :
  W y -> rho y *: u y = g y /\
  ((rho y = 0 /\ u y = 0) \/ (0 < rho y /\ NV (u y) = 1)).
Proof.
move=> wy.
have ay := norm_coordinate_forward_range chart wy.
have len := aer_inward_geodesic_speed ay.
move: (inner_norm_nonnegative hA (phi y)); rewrite le_eqVlt=> /orP[/eqP eqn|eqn].
- have zero : g y = 0 by apply/eqP; rewrite -(inner_norm_eq0 hB) len -eqn.
  rewrite zero scaler0 scaler0; split=> //; by left.
have nz := lt0r_neq0 eqn.
rewrite scalerA mulfV // scale1r; split=> //; right; split=> //.
have pos : 0 < (rho y)^-1 by rewrite invr_gt0.
by rewrite inner_normZ len (gtr0_norm pos) mulVf.
Qed.

(** Source for [aer_inward_geodesic_differential]: blueprint
    eq:in:horizontalidentity. Compute the differential of the
    ambient extension of the squared distance, then restrict
    it to tangent vectors. *)
Lemma aer_inward_geodesic_differential :
  exists L : V -> Hom V R^o, is_norm_class_one_field NV abs W s L /\
    forall y v, S y -> W y -> Tan y v -> L y v = 2*rho y*B (u y) v.
Proof.
have cg := norm_class_lower (leqnSn 1) (norm_coordinate_class_forward chart).
have bound (x y : E) : `|B0 x y| <= 1*(N x*N y) by rewrite mul1r; exact: inner_cauchy.
have eqn : s = (fun x => B0 (phi x) (phi x)).
  by apply: funext=> x; exact: inner_norm_sqr.
have bb : norm_bounded_bilinear N N abs B0.
  split; first exact (inner_bilinear hA).
  by exists 1; split=> //; exact: ler01.
have smooth := @norm_class_bilinear R V E E R^o NV N N abs GV GN GN GA
  W phi phi B0 1 bb cg cg.
have [L dl] := (@norm_class_firstP R V R^o NV abs GV GA W _).1 smooth.
exists L; rewrite eqn; split=> // y v sy wy tv.
have d := @dc y wy.
have rule := @norm_differential_bilinear_product R V E E R^o NV N N abs GV GN GN GA
  B0 (inner_bilinear hA) 1 W phi phi y (C y) (C y) ler01 bound d d.
rewrite (norm_differential_unique GV GA (norm_class_one_differential dl wy) rule).
change (B0 (C y v) (phi y) + B0 (phi y) (C y v) = 2*rho y*B (u y) v).
have ay := norm_coordinate_forward_range chart wy.
have [_ inv _] := @aer_chart_tangent R m n S W A phi psi chart C M dc dm _ ay.
rewrite (norm_coordinate_base_inverse chart sy wy) in inv.
rewrite (inner_symmetric hA (C y v)) -(@gauss _ ay (C y v)) (inv _ tv).
by rewrite -mulrA -(inner_scalel hB) (aer_inward_geodesic_vector wy).1; ring.
Qed.

Variables (U : set Y) (k : R).
Hypotheses (tube : @aer_nearest_tube R n m S U k)
  (surface : @is_euclidean_submanifold R n m 2 S) (sw : S `<=` W).

(** Source for [aer_inward_geodesic_distance]: blueprint
    in:new-variables and eq:in:horizontalidentity. *)
Theorem aer_inward_geodesic_distance :
  @aer_base_distance R n U m S W s rho u.
Proof.
split.
- move=> x ux; exact (@sw _ (aer_tube_range tube ux)).
- done.
- move=> y sy wy; apply: (height_projector_fixed surface sy).
  have ay := norm_coordinate_forward_range chart wy.
  have [_ _ image] := @aer_chart_tangent R m n S W A phi psi chart C M dc dm _ ay.
  rewrite (norm_coordinate_base_inverse chart sy wy) in image.
  rewrite image; exists ((rho y)^-1 *: phi y)=> //.
  by rewrite (linZ (hom_linear _)).
- move=> y _ wy; exact (aer_inward_geodesic_vector wy).2.
exact aer_inward_geodesic_differential.
Qed.
End InwardDistance.
