(** OpenAI (2026), Lemma 8.1. The second derivative at the centre of normal coordinates. *)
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

From Federer Require Import AdjointLaws NormedCurveDerivativeUP NormDifferentialBilinearProduct
  NormBilinearDifferentialAlgebra NormBoundedBilinearUP InnerCauchy.
From OpenAI2026aer Require Import InwardIsometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardGauss.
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
Variables (U : set Y) (s rho : V -> R) (u : V -> V).
Hypotheses (dist : @aer_base_distance R n U m S W s rho u)
  (normal : @aer_inward_normal R m n A psi rho) (origin : A 0).
Local Notation B0 := (@euclidean_inner_product R m).
Local Notation j := (fun x => J (M x)).
Local Notation b := (psi 0).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation Tan y := (norm_tangent_cone NV S y).
Variable D : Hom E H.
Hypothesis diff : has_norm_differential N ON A M 0 D.


(** Source for [aer_inward_gauss]: blueprint in:collar
    and in:frequency, Gauss' lemma. *)
Lemma aer_inward_gauss (v w : E) t :
  A (t *: v) -> B (M (t *: v) v) (M (t *: v) w) = B0 v w.
Proof.
move=> ax; case: (eqVneq t 0)=> [->|ne].
- rewrite scale0r.
  have iso := @aer_inward_isometry R m n S W A phi psi chart C M cm dc dm U s rho u
    dist normal origin.
  have diag z : B (M 0 z) (M 0 z) = B0 z z
    by rewrite -(inner_norm_sqr hB) -(inner_norm_sqr hA) iso.
  have sum := diag (v+w).
  rewrite (linD (hom_linear _)) (bilDl (inner_bilinear hB)) !(bilDr (inner_bilinear hB))
    (bilDl (inner_bilinear hA)) !(bilDr (inner_bilinear hA))
    (inner_symmetric hB (M 0 w) (M 0 v)) (inner_symmetric hA w v) !diag in sum.
  by lra.
apply: (mulfI ne).
rewrite -(inner_scalel hB) -(linZ (hom_linear _)) -(inner_scalel hA)
  (aer_inward_chart_radial chart dc dm dist normal ax) (inner_scalel hB).
exact (esym (@aer_inward_chart_pair R m n S W A phi psi chart C M dc dm U s rho u dist normal _ w ax)).
Qed.

(** Source for [aer_inward_gauss_derivative]: blueprint in:collar.
    Along the radial line the scalar product is constant, so
    the corresponding directional derivative vanishes. *)
Lemma aer_inward_gauss_derivative (v w : E) :
  B (D v v) (M 0 w) + B (D v w) (M 0 v) = 0.
Proof.
have [P [dp evalp]] := @aer_fixed_differential R E V N NV GN GV ON GO (op m n)
  E N GN A M 0 D v diff.
have [Q [dq evalq]] := @aer_fixed_differential R E V N NV GN GV ON GO (op m n)
  E N GN A M 0 D w diff.
have high y z : `|B y z| <= 1 * (NV y * NV z) by rewrite mul1r; exact: inner_cauchy.
have rule := @norm_differential_bilinear_product R E V V R^o N NV NV abs GN GV GV GA
  B (inner_bilinear hB) 1 A (fun x => M x v) (fun x => M x w)
  0 P Q ler01 high dp dq.
have limit := norm_differential_directional_limit GN GA rule v.
have zero := @aer_inward_gauss v w 0 (ltac:(by rewrite scale0r)).
rewrite scale0r in zero.
have eqn : B (P v) (M 0 w)+B (M 0 v) (Q v) = 0.
  apply: (punctured_norm_limit_unique GA limit).
  move=> e ep.
  have [r [rp domain]] := norm_differential_interior diff.
  have vn := inner_norm_nonnegative hA v.
  have low : 0 < N v + 1 by lra.
  exists (r/(N v+1)); split; first exact (divr_gt0 rp low).
  move=> t /andP[_ ts].
  rewrite ltr_pdivlMr // in ts.
  have close : N (t *: v) < r.
    rewrite inner_normZ; apply: (le_lt_trans _ ts).
    by apply: ler_wpM2l; [exact: normr_ge0|rewrite lerDl].
  have ax := domain _ close; rewrite add0r in ax.
  by rewrite add0r (@aer_inward_gauss _ _ _ ax) zero subrr scaler0 subrr normr0.
by rewrite evalp evalq (inner_symmetric hB (M 0 v)) in eqn.
Qed.

(** Source for [aer_inward_gauss_orthogonal]: blueprint in:collar.
    Polarise the radial identity. The symmetry of the second
    derivative gives three equations in the three pairings. *)
Lemma aer_inward_gauss_orthogonal v w z :
  B (D v w) (M 0 z) = 0.
Proof.
have sym := @aer_second_symmetric R E V N NV GN GV ON (op m n) A psi M 0 D dm diff.
have mixed y t s0 :
    2*B (D y t) (M 0 s0)+B (D y s0) (M 0 t)+B (D t s0) (M 0 y) = 0.
  have one := aer_inward_gauss_derivative y s0.
  have two := aer_inward_gauss_derivative t s0.
  have both := aer_inward_gauss_derivative (y+t) s0.
  rewrite (linD (hom_linear D)) !hom_addE !(linD (hom_linear _))
    !(bilDl (inner_bilinear hB)) !(bilDr (inner_bilinear hB)) (sym y t) in both.
  lra.
have first := mixed v w z.
have second := mixed v z w.
have third := mixed w z v.
rewrite (sym w z) in second.
rewrite (sym v w) (sym v z) in third.
lra.
Qed.

(** Source for [aer_inward_gauss_normal]: blueprint in:collar
    and eq:in:horizontalidentity. At the centre the second
    derivative is normal. *)
Theorem aer_inward_gauss_normal :
  @is_euclidean_submanifold R n m 2 S -> forall v w, tau b (D v w) = 0.
Proof.
move=> surface v w.
have [sy _] := norm_coordinate_backward_membership chart origin.
have [_ _ image] := @aer_chart_tangent R m n S W A phi psi chart C M dc dm 0 origin.
pose plane := aer_tangent_plane surface sy.
have sym := orthogonal_projector_symmetric (projection_grassmannP plane).
apply: (inner_vectors_ext hB)=> y.
have tan := aer_tangent_range surface y sy; rewrite image in tan.
have [z _ eqn] := tan.
by rewrite -(@aer_tangent_planeE R n m S b surface sy) -sym aer_tangent_planeE
  -eqn (inner_symmetric hB) aer_inward_gauss_orthogonal (bil0r (inner_bilinear hB)).
Qed.
End InwardGauss.
