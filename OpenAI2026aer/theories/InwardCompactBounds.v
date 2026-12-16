(** OpenAI (2026), Lemma 8.1. Uniform bounds on a fixed chart patch. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology
  set_interval lra ring realfun normedtype.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  NormRegularityLocal ProductInnerDifferential NormBoundedLinearTopology
  InnerMetric InnerNorm InnerCauchy InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound
  HomSpaceTopology NormClassZeroWhole EuclideanDistributionMeasureContext NormPowerScalar
  NormClassOneDirectionalField CoordinateClassSuccessor NormPartialDerivative
  RealMetricBackground RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives
  OrthonormalFamilies NormCompactFunctionBound NormClassOneRestriction EuclideanClosedSupportTubeNorm.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors.
From OpenAI2026aer Require Import BundleCut MeanHeightCalculus.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardCompactBounds.
Variables (R : realType) (m : nat).
Local Notation V := (R_n R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation line := (real_line_metric R).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation H := (Hom V R^o).
Local Notation D := (@has_real_curve_derivative R).
Local Notation e := (@coordinate_basis R m).


(** Source for [aer_inward_compact_derivative]: blueprint eq:in:radialfield.
    A continuously differentiable map has a bounded differential
    on a compact subset of its domain. Bound the partial derivatives
    separately in an orthonormal basis. *)
Theorem aer_inward_compact_derivative (Y : lmodType R) (NY : Y -> R)
    (GY : is_real_norm NY) (A K : set X) (f : V -> Y) (F : V -> Hom V Y) :
  compact K -> K `<=` A -> is_norm_class_one_field N NY A f F ->
  exists C : R, 0 < C /\ forall x, K x -> forall v, NY (F x v) <= C*N v.
Proof.
move=> ck ka df.
have orth := @coordinate_basis_orthonormal R m.
have unit i : N (e i) = 1.
  by apply: inner_norm_value; [exact: ler01|rewrite orth eqxx /= expr1n].
have each i : exists c : R, 0 < c /\ forall x, K x -> NY (F x (e i)) <= c.
  exact (@norm_class_zero_compact_bounded R V Y N NY GN GY A K (fun x => F x (e i))
    ((inner_norm_compact_topology_iff hB K).1 ck) ka
    (@norm_class_one_directional_continuous R V Y N NY GN GY A f F (e i) df)).
have [c bound] := choice each.
pose C := \sum_(i < m) c i.
have cn : 0 <= C by apply: sumr_ge0=> i _; exact (ltW (bound i).1).
exists (C+1); split; first by lra.
move=> x kx v.
have nn := inner_norm_nonnegative hB v.
have le : C <= C+1 by lra.
apply: (le_trans _ (ler_wpM2r nn le)).
rewrite -(hom_as_linearE (F x)) {1}(@orthonormal_expansion R V B hB m e
  (@coordinate_basisP R m) orth v) linear_sum.
apply: (le_trans (real_seminorm_sum GY.1 _)).
rewrite /C mulrC mulr_sumr; apply: ler_sum=> i _.
rewrite linearZ (real_seminorm_scale GY.1).
have cs := inner_cauchy hB v (e i).
rewrite unit mulr1 in cs.
exact (ler_pM (normr_ge0 _) (real_seminorm_nonnegative GY.1 _) cs ((bound i).2 x kx)).
Qed.

Local Notation ball r := [set x : V | N x^+2 < r^+2].

(** Source for [aer_inward_density_product]: blueprint in:collar.
    Include the volume density in the scalar source. A bounded
    first derivative of the density is sufficient, since the
    chart radius is at most one. *)
Theorem aer_inward_density_product (r C L : R) (A : set X)
    (f g : V -> R) (F G : V -> H) :
  0 < r -> r <= 1 -> 0 <= C -> 0 <= L -> ball r `<=` A ->
  is_norm_class_one_field N abs A f F ->
  (forall x, ball r x -> `|f x| <= C /\ forall v, `|F x v| <= C*N v) ->
  is_norm_class_one_field N abs (ball r) g G ->
  (forall x, ball r x -> `|g x| <= L /\ forall v, `|G x v| <= L/r*N v) ->
  exists P : V -> H, is_norm_class_one_field N abs (ball r) (fun x => f x*g x) P /\
    forall x, ball r x ->
      `|f x*g x| <= 2*C*L /\ forall v, `|P x v| <= (2*C*L)/r*N v.
Proof.
move=> rp r1 cn ln sub df bf dg bg.
have op x (bx : ball r x) := norm_differential_interior (norm_class_one_differential dg bx).
have sf := norm_class_one_field_open_restriction sub op df.
have [P [dp eval]] := aer_scalar_field_product sf dg.
exists P; split=> // x bx.
have [fx fp] := bf x bx.
have [gx gp] := bg x bx.
have cl := mulr_ge0 cn ln.
split.
- rewrite normrM; apply: (le_trans (ler_pM (normr_ge0 _) (normr_ge0 _) fx gx)).
  rewrite -mulrA; lra.
move=> v.
have le : L <= L/r by rewrite ler_pdivlMr //; exact (ler_piMr ln r1).
rewrite (eval _ _ bx); apply: (le_trans (ler_normD _ _)).
rewrite !normrM.
apply: (le_trans (lerD (ler_pM (normr_ge0 _) (normr_ge0 _) (fp v) (le_trans gx le))
  (ler_pM (normr_ge0 _) (normr_ge0 _) fx (gp v)))).
have eqn : C*N v*(L/r) + C*(L/r*N v) = 2*C*L/r*N v by ring.
by rewrite eqn.
Qed.
End InwardCompactBounds.
