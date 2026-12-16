(** OpenAI (2026), Lemma 8.1. The derivative of the normal chart at its centre. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardIsometry.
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


(** Source for [aer_inward_unit_speed]: blueprint in:collar.
    The radial identity includes the orientation and the speed.
    Here only the speed is needed. *)
Lemma aer_inward_unit_speed (v : E) (t : R) :
  0 < t -> A (t *: v) -> NV (M (t *: v) v) = N v.
Proof.
move=> tp ax.
have [sy wy] := norm_coordinate_backward_membership chart ax.
have eqn := aer_inward_chart_radial chart dc dm dist normal ax.
have len : NV (M (t *: v) (t *: v)) = N (t *: v).
  rewrite eqn inner_normZ (ger0_norm (inner_norm_nonnegative hA _)).
  case: (aer_distance_unit dist sy wy)=> [[nil _]|[_ unit]].
  - by rewrite -(aer_inward_chart_distance normal ax) nil mul0r.
  by rewrite unit mulr1.
rewrite (linZ (hom_linear _)) !inner_normZ (gtr0_norm tp) in len.
exact (mulfI (lt0r_neq0 tp) len).
Qed.

(** Source for [aer_inward_isometry]: blueprint eq:in:localscalar.
    Approach the centre along a radial line. Continuity of the
    derivative gives the norm of the derivative at the centre,
    even though the direction field has no such limit. *)
Theorem aer_inward_isometry (v : E) : NV (M 0 v) = N v.
Proof.
case: (eqVneq v 0)=> [->|ne]; first by rewrite (lin0 (hom_linear _)) !inner_norm0.
have vp : 0 < N v by rewrite lt_neqAle eq_sym inner_norm_eq0 ne inner_norm_nonnegative.
pose d := `|N v-NV (M 0 v)|.
suff nil : d = 0 by apply/eqP; move/eqP: nil; rewrite /d normr_eq0 subr_eq0 eq_sym.
case: (eqVneq d 0)=> // nz.
have dp : 0 < d by rewrite lt_neqAle eq_sym nz normr_ge0.
pose e := (d/2)/N v.
have ep : 0 < e := divr_gt0 (divr_gt0 dp (ltr0n R 2)) vp.
have [domain cont] := norm_class_continuous cm origin.
have [a [ap inside]] := domain.
have [c [cp near]] := cont _ ep.
pose t := (Num.min a c/2)/N v.
have low : 0 < Num.min a c by rewrite lt_min ap cp.
have tp : 0 < t by rewrite /t !divr_gt0.
have size : N (t *: v) = Num.min a c/2.
  by rewrite inner_normZ (gtr0_norm tp) /t divfK ?gt_eqF.
have left : Num.min a c <= a by rewrite ge_min lexx.
have right : Num.min a c <= c by rewrite ge_min lexx orbT.
have ax := inside (t *: v) (ltac:(by rewrite size; lra)).
have bound := near (t *: v) ax (ltac:(by rewrite size; lra)).
rewrite add0r in ax bound.
have high := norm_operator_bound (op m n (M (t *: v)-M 0)) v.
rewrite (linB (hom_eval_linear _)) in high.
have diff := inner_norm_reverse_triangle hB (M (t *: v) v) (M 0 v).
rewrite (aer_inward_unit_speed tp ax) in diff.
have small : d <= e*N v := le_trans diff (le_trans high (ler_wpM2r (ltW vp) (ltW bound))).
by rewrite /e divfK ?gt_eqF // in small; lra.
Qed.

(** Source for [aer_inward_origin_volume]: blueprint eq:in:localscalar.
    Polarisation identifies the scalar product. The volume
    density at the centre is consequently one. *)
Theorem aer_inward_origin_volume : j 0 = 1.
Proof.
apply: euclidean_orthogonal_top_jacobian_one=> x y.
change (B (M 0 x) (M 0 y) = B0 x y).
have diag v : B (M 0 v) (M 0 v) = B0 v v.
  by rewrite -(inner_norm_sqr hB) -(inner_norm_sqr hA) aer_inward_isometry.
have sum := diag (x+y).
rewrite (linD (hom_linear _))
  (bilDl (inner_bilinear hB)) !(bilDr (inner_bilinear hB))
  (bilDl (inner_bilinear hA)) !(bilDr (inner_bilinear hA))
  (inner_symmetric hB (M 0 y) (M 0 x)) (inner_symmetric hA y x)
  !diag in sum.
lra.
Qed.

(** Source for [aer_inward_origin_bounds]: blueprint eq:in:localscalar.
    Use the derivative and the volume density in a common
    neighbourhood of the centre. *)
Theorem aer_inward_origin_bounds (e : R) :
  0 < e -> exists d, 0 < d /\ forall x,
    N x <= d -> [ /\ A x, `|NV (psi x-b)-N x| <= e*N x & `|j x-1| <= e ].
Proof.
move=> ep.
have diff := @dm _ origin.
have [a [ap inside]] := norm_differential_interior diff.
have [d [dp near]] := norm_differential_remainder diff ep.
have cj := aer_chart_volume_class chart cm dc dm.
have [c [cp density]] := (norm_class_continuous cj origin).2 _ ep.
have pos : 0 < Num.min a (Num.min c d) by rewrite !lt_min ap cp dp.
exists (Num.min a (Num.min c d)/2); split; first by lra.
move=> x nx.
have hi : N x < Num.min a (Num.min c d) by lra.
rewrite !lt_min in hi; move/andP: hi=> [ax /andP[cx dx]].
have member := inside x ax.
have err := near _ member dx.
have vol := density _ member cx.
rewrite add0r in member err vol.
split=> //.
- have le := le_trans (inner_norm_reverse_triangle hB _ _) err.
  by rewrite aer_inward_isometry in le.
by rewrite -aer_inward_origin_volume; exact (ltW vol).
Qed.
End InwardIsometry.
