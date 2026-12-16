(** OpenAI (2026), Lemma 8.1. The first derivative bound for a scalar multiplier. *)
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
  NormDifferentialLocal NormDifferentialLinear NormDifferentialArithmetic ScalarCoefficients
  NormHigherCurveDerivativeUP NormClassOneActualField.
From Allard Require Import AllardRadialScalarRegularity AllardSliceProfile.
From OpenAI2026aer Require Import BundleCut RadiusSquare MeanHeightCalculus ScalarWeight
  InwardCollarDepth InwardCutoffProfile InwardZeroExtension RadialKernel RadialWeights
  InwardCutError InwardGradient InwardCompactBounds MeanCutoff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardMultiplier.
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
Local Notation ball r := [set x : V | N x^+2 < r^+2].

(** Source for [aer_inward_unit]: blueprint in:collar.
    Measure the first derivative in the chart in units of the
    radius. Only points of the open ball are used. *)
Definition aer_inward_unit (r : R) (g : V -> R) :=
  exists G : V -> H, is_norm_class_one_field N abs (ball r) g G /\
    forall x, ball r x -> `|g x| <= 1 /\ forall v, `|G x v| <= 1/r*N v.

(** Source for [aer_inward_domain]: blueprint in:collar.
    The ball described by squared radii is open. *)
Lemma aer_inward_domain (r : R) :
  0 < r -> forall x, ball r x -> norm_domain_interior N (ball r) x.
Proof.
move=> rp x bx.
have low : N x < r.
  by rewrite ltNge -(ler_sqr (ltW rp) (inner_norm_nonnegative hB x)) -ltNge.
exists (r-N x); split; first by rewrite subr_gt0.
move=> v small.
have high : N (x+v) < r.
  apply: (le_lt_trans (inner_norm_triangle hB x v)); by lra.
by rewrite /= ltNge (ler_sqr (ltW rp) (inner_norm_nonnegative hB _)) -ltNge.
Qed.

(** Source for [aer_inward_unit_one]: blueprint eq:in:thinmass.
    The constant multiplier gives the signed estimate. *)
Lemma aer_inward_unit_one (r : R) : 0 < r -> aer_inward_unit r (fun _ => 1).
Proof.
move=> rp.
have op := aer_inward_domain rp.
have cf := @norm_class_constant R V R^o N abs GN GA (ball r) 1 1 op.
exists (fun _ => 0); split.
- apply: (@norm_class_one_actual_field R V R^o N abs GN GA (ball r) _ _
    ((@norm_class_firstP R V R^o N abs GN GA (ball r) _).1 cf)).
  move=> x bx; exact (norm_differential_constant GN GA 1 (op x bx)).
move=> x bx; split; first by rewrite normr1.
move=> v; rewrite (lin0 (hom_eval_linear _)) normr0.
exact (mulr_ge0 (ltW (divr_gt0 ltr01 rp)) (inner_norm_nonnegative hB v)).
Qed.

(** Source for [aer_inward_unit_scale]: blueprint eq:in:collarestimates.
    Divide by a positive common bound for the multiplier and
    its scaled first derivative. *)
Lemma aer_inward_unit_scale (r c : R) (g : V -> R) (G : V -> H) :
  0 < c -> is_norm_class_one_field N abs (ball r) g G ->
  (forall x, ball r x -> `|g x| <= c /\ forall v, `|G x v| <= c/r*N v) ->
  aer_inward_unit r (fun x => g x/c).
Proof.
move=> cp dg cap.
have [P [dp eval]] := aer_scalar_field_factor c^-1 dg.
have eqn : (fun x => c^-1*g x) = (fun x => g x/c) by apply: funext=> x; rewrite mulrC.
rewrite eqn in dp.
exists P; split=> // x bx.
have [val der] := cap x bx.
have cn : 0 <= c^-1 by rewrite invr_ge0 ltW.
split.
- by rewrite normrM (ger0_norm cn) ler_pdivrMr // mul1r.
move=> v; rewrite (eval _ _ bx) normrM (ger0_norm cn).
apply: (le_trans (ler_wpM2l cn (der v))).
by rewrite !mulrA (mulVf (lt0r_neq0 cp)).
Qed.

Variables (f df : R -> R) (M : R).
Hypothesis profile : aer_inward_profile f df M.
Variables (p : nat) (c : R).
Hypotheses (mp : (0 < m)%N) (p3 : (3 <= p)%N) (c1 : 1 <= c).

(** Source for [aer_inward_weighted_solution]: blueprint eq:in:radialfield.
    The constant may be chosen before the radius and the
    multiplier. The density j and its derivative have a fixed
    bound on the compact coordinate patch. *)
Theorem aer_inward_weighted_solution :
  exists L : R, 0 < L /\ forall (r h : R) (A : set X) (j g : V -> R) (P : V -> H),
    0 < r -> r <= 1 -> 0 < h -> 8*h <= 1 -> ball r `<=` A ->
    is_norm_class_one_field N abs A j P ->
    (forall x, ball r x -> `|j x| <= c /\ forall v, `|P x v| <= c*N v) ->
    aer_inward_unit r g ->
    exists F D0, @aer_inward_solution R m f p r h L (fun x => j x*g x) F D0.
Proof.
have cp := lt_le_trans ltr01 c1.
have pos : 0 < 2*c*1 by rewrite mulr1 mulr_gt0 ?ltr0n.
have [L [lp solve]] := @aer_inward_gradient R m f df M profile p (2*c*1) mp p3 pos.
exists L; split=> // r h A j g P rp r1 hp small sub dj cap [G [dg bound]].
have [D0 [d0 bounds]] := aer_inward_density_product rp r1 (ltW cp) ler01
  sub dj cap dg bound.
exact (solve r h _ D0 rp hp small d0 bounds).
Qed.
End InwardMultiplier.
