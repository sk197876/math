(** OpenAI (2026), Lemma 2.5. Recover the bounds for
    the divided columns from the scaled chart data. *)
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
From OpenAI2026aer Require Import ChartCoordinates ChartTrace.

From OpenAI2026aer Require Import CoordinateTest.

From Federer Require Import InnerNormInequalities.
From OpenAI2026aer Require Import ScalarFrame ScalarFactors.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScalarMetric.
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
Local Notation tr := (@trace_Hom R (euclidean_two_nonzero R) E _
  (@coordinate_basis R m) (@coordinate_basisP R m)).
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).

Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation a := (fun x => J (M x)).
Local Notation outer := [set x : X | N x < 4].
Local Notation e := (@coordinate_basis R m).
Variables (c s L A0 : R).
Local Notation b := (fun x => c * a x).
Local Notation col := (aer_scalar_column M).

(** Source for [aer_scalar_chart_bounds]: blueprint lt:scalar
    and eq:st:scaled-volume. Here s is the working radius and c
    the inverse volume scale. Only the first derivatives of
    the scaled volume and of the scaled chart columns enter. *)
Record aer_scalar_chart_bounds : Prop := {
  aer_scalar_lower_metric : forall x, outer x -> forall v, s*N v <= L * NV (M x v);
  aer_scalar_upper_metric : forall x, outer x -> forall i, NV (M x (e i)) <= s*L;
  aer_scalar_column_derivative : forall x, outer x -> forall D,
    has_norm_differential N ON A M x D ->
    forall v i, NV (D v (e i)) <= s*L*N v;
  aer_scalar_volume_derivative : forall x, outer x -> forall D,
    has_norm_differential N abs A b x D -> forall v, `|D v| <= L*N v
}.

Hypotheses (cp : 0 < c) (sp : 0 < s) (sl : s <= L) (ap : 0 < A0)
  (bounds : aer_scalar_chart_bounds)
  (density : forall x, outer x -> A0^-1 <= b x <= A0).

(** Source for [aer_scalar_column_identity]: blueprint lt:new-chart-volume.
    Multiply the divided column by the scaled volume factor. *)
Lemma aer_scalar_column_identity i x :
  A x -> b x *: col i x = c *: M x (e i).
Proof.
move=> ax.
have nz := lt0r_neq0 (@aer_chart_volume_positive R m n S W A phi psi chart C M dc dm x ax).
by rewrite /aer_scalar_column scalerA mulfK.
Qed.

(** Source for [aer_scalar_column_length]: blueprint lt:scalar.
    The factor s must be retained for differentiation. *)
Lemma aer_scalar_column_length i x :
  A x -> outer x ->
  NV (col i x) <= c*s*(A0*L) /\ NV (col i x) <= c*aer_scalar_column_factor A0 L.
Proof.
move=> ax ux.
have lb := (andP (@density x ux)).1.
have bp := lt_le_trans (ltac:(by rewrite invr_gt0) : 0 < A0^-1) lb.
have eq := congr1 NV (aer_scalar_column_identity i ax).
rewrite (inner_normZ hB _ (col i x)) (inner_normZ hB c)
  (gtr0_norm bp) (gtr0_norm cp) in eq.
apply: (aer_scalar_factor_length ap (le_trans (ltW sp) sl) cp sp sl lb (inner_norm_nonnegative hB _)).
by rewrite eq; exact (ler_wpM2l (ltW cp) (aer_scalar_upper_metric bounds ux i)).
Qed.

(** Source for [aer_scalar_column_differential]: blueprint lt:scalar.
    Differentiate the product identity. This avoids any estimate
    for a derivative of the inverse chart off the surface. *)
Lemma aer_scalar_column_differential i x (D : H) :
  A x -> outer x -> has_norm_differential N NV A (col i) x D ->
  forall v, b x * NV (D v) <= c*(s*L*N v) + L*N v * NV (col i x).
Proof.
move=> ax ux cd v.
have [DM dM] := (@norm_class_firstP R E H N ON GN GO A M).1 cm.
have ca := aer_chart_volume_class chart cm dc dm.
have cb := @norm_class_scale R E R^o N abs GN GA A a c 1 ca.
have [Db db] := (@norm_class_firstP R E R^o N abs GN GA A b).1 cb.
have d1 := norm_class_one_differential db ax.
have d2 := norm_class_one_differential dM ax.
have [T0 [dt rule]] := @aer_fixed_differential R E V N NV GN GV ON GO
  (op m n) E N GN A M x (DM x) (e i) d2.
have prod := @norm_differential_scalar_product R E V N NV GN GV A b (col i) x _ _ d1 cd.
have scale := @norm_differential_scale R E V N NV GN GV A _ x _ c dt.
have same y (ay : A y) := aer_scalar_column_identity i ay.
have eq := norm_differential_unique GN GV (norm_differential_domain_agreement GN same prod) scale.
have val := congr1 (fun F : H => F v) eq.
change (Db x v *: col i x + b x *: D v = c *: T0 v) in val.
have id : b x *: D v = c *: DM x v (e i) - Db x v *: col i x.
  by rewrite -rule -val (addrC (Db x v *: col i x)) addrK.
have bp := lt_le_trans (ltac:(by rewrite invr_gt0) : 0 < A0^-1) (andP (@density x ux)).1.
rewrite -{1}(gtr0_norm bp) -inner_normZ id.
apply: (le_trans (inner_norm_triangle hB _ _)).
rewrite inner_normN (inner_normZ hB c) (inner_normZ hB _ (col i x)) (gtr0_norm cp).
exact (lerD (ler_wpM2l (ltW cp) (aer_scalar_column_derivative bounds ux d2 v i))
  (ler_wpM2r (inner_norm_nonnegative hB _) (aer_scalar_volume_derivative bounds ux d1 v))).
Qed.

(** Source for [aer_scalar_frame_estimate]: blueprint lt:scalar.
    State the resulting estimate for all coordinate directions
    with one constant independent of the test. *)
Theorem aer_scalar_frame_estimate :
  aer_scalar_frame_bounds A M (c*aer_scalar_column_factor A0 L).
Proof.
move=> i x ax ux.
have [len high] := aer_scalar_column_length i ax ux.
have ln := le_trans (ltW sp) sl.
have low := aer_scalar_lower_metric bounds ux.
split=> //.
- move=> v; exact (aer_scalar_factor_direction ap ln cp sp
    (inner_norm_nonnegative hA v) (low v) len).
move=> D cd v.
exact (aer_scalar_factor_derivative ap ln cp (andP (@density x ux)).1
  (inner_norm_nonnegative hA v) (low v) len (inner_norm_nonnegative hB _)
  (aer_scalar_column_differential ax ux cd v)).
Qed.
End ScalarMetric.
