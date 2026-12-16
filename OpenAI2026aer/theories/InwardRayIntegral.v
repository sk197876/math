(** OpenAI (2026), Lemma 8.1. Differentiation of the radial primitive. *)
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
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives TopologicalProductMaps
  NormMetricJointScale NormMetricContinuity RealDilationSlack.
From OpenAI2026aer Require Import BundleCut ContactAction ContactInterval ContactDerivative
  ContactPrimitive InwardDirection InwardRescaling.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardRayIntegral.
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
Local Notation I12 := (@aer_contact_integral R 1 2).
Local Lemma inward_interval_order : (1 : R) <= 2.
Proof. by lra. Qed.
Local Notation act := (@aer_contact_interval_action R 1 2 inward_interval_order).
Local Notation segment := (@segment_compact R 1 2).

(** Source for [aer_inward_ray_integral]: blueprint in:collar.
    The variable of integration is the ratio of two radii.
    In the wide collar the support of the integrand ends by
    the time this ratio reaches two. *)
Definition aer_inward_ray_integral (k : nat) (f : V -> R) (x : V) :=
  I12 (fun t => t^+k * f (t*:x)).

Local Notation ray := aer_inward_ray_integral.

(** Source for [aer_inward_ray_value]: blueprint eq:in:radialfield.
    The compact interval of dilation parameters is fixed. *)
Lemma aer_inward_ray_value (k : nat) (f : X -> line) :
  continuous f -> continuous (fun x : X => (ray k f x : line)).
Proof.
move=> cf.
exact (@aer_contact_action_continuous R line _ _ _ act X _ segment
  (@aer_inward_ray_continuous R m k _ cf)).
Qed.

(** Source for [aer_inward_ray_path]: blueprint eq:in:radialfield.
    Restrict the joint integrand to a path in the second variable. *)
Lemma aer_inward_ray_path (k : nat) (f : X -> line) (x v : V) :
  continuous f ->
  continuous (fun p : line * line => (p.1^+k * f (p.1 *: (x+p.2*:v)) : line)).
Proof.
move=> cf.
have cv : continuous (fun p : line * line => (x+p.2*:v : X)).
  move=> p; exact (continuous_comp (@second_projection_continuous line line p)
    (@aer_inward_path R m x v p.2)).
have pair := topological_pair_continuous (@first_projection_continuous line line) cv.
move=> p; exact (continuous_comp (pair p) (@aer_inward_ray_continuous R m k _ cf _)).
Qed.

(** Source for [aer_inward_ray_differential]: blueprint eq:in:radialfield.
    The differential under the integral acquires one power of
    the dilation parameter. This calculation uses continuous
    first derivatives only. *)
Theorem aer_inward_ray_differential (k : nat) (f : V -> R) (L : V -> H) :
  is_norm_class_one_field N abs setT f L ->
  exists L0 : V -> H, is_norm_class_one_field N abs setT (ray k f) L0 /\
    forall x v, L0 x v = ray k.+1 (fun y => L y v) x.
Proof.
move=> df.
have cf : continuous (f : X -> line).
  move=> x; exact (@aer_scalar_continuous_at R m setT f x (norm_class_one_zero df) I).
have dc := aer_inward_direction_continuous df.
apply: (@aer_inward_directional_field R m (ray k f) (fun x v => ray k.+1 (fun y => L y v) x)
  (@aer_inward_ray_value k _ cf)
  (fun v => @aer_inward_ray_value k.+1 _ (dc v)))=> x v.
pose F (p : line * line) := p.1^+k * f (p.1 *: (x+p.2*:v)).
pose G (p : line * line) := p.1^+k.+1 * L (p.1 *: (x+p.2*:v)) v.
have der (t u : R) : D (fun s => F (t,s)) u (G (t,u)).
  have eqn s : t *: (x+s*:v) = t*:x + s*:(t*:v).
    by rewrite scalerDr !scalerA mulrC.
  have linear : (fun s => F (t,s)) = (fun s => t^+k * f (t*:x+s*:(t*:v))).
    by apply: funext=> s; rewrite /F /= eqn.
  have mul : G (t,u) = t^+k * L (t*:x + u*:(t*:v)) (t*:v).
    rewrite /G /= eqn (linZ (hom_linear _)) exprS.
    change (t*t^+k * L (t*:x + u*:(t*:v)) v = t^+k * (t * L (t*:x + u*:(t*:v)) v)).
    ring.
  rewrite linear mul; apply: real_curve_derivative_scale.
  apply: aer_inward_line.
  exact (norm_class_one_differential df I).
have h := @aer_contact_action_derivative R line _ _ _ act F G 0 1 segment
  (@aer_inward_ray_path k _ x v cf) (@aer_inward_ray_path k.+1 _ x v (dc v)) ltr01
  (fun t u _ _ => der t u).
by rewrite /G /= scale0r addr0 in h.
Qed.

(** Source for [aer_inward_ray_radial]: blueprint in:collar.
    Integrate the derivative of the product of the source with
    the m-th power of the radius ratio. The value at two vanishes
    on the part of the collar where the field is used. *)
Theorem aer_inward_ray_radial (k : nat) (f : V -> R) (L : V -> H) (x : V) :
  is_norm_class_one_field N abs setT f L -> f (2*:x) = 0 ->
  k.+1%:R * ray k f x + ray k.+1 (fun y => L y x) x = -f x.
Proof.
move=> df zero.
pose F (t : R) := t^+k * f (t*:x).
pose G (t : R) := t^+k.+1 * L (t*:x) x.
pose J (t : R) := t^+k.+1 * f (t*:x).
pose c := (k.+1%:R : R).
have cf : continuous (f : X -> line).
  move=> y; exact (@aer_scalar_continuous_at R m setT f y (norm_class_one_zero df) I).
have cF : continuous (F : line -> line).
  exact (@aer_contact_fibre R line X _ x (@aer_inward_ray_continuous R m k _ cf)).
have cG : continuous (G : line -> line).
  exact (@aer_contact_fibre R line X _ x (@aer_inward_ray_continuous R m k.+1 _
    (@aer_inward_direction_continuous R m f L df x))).
have cL : continuous (fun t : line => (c*F t : line)).
  move=> t; apply: (@continuousM R line (fun _ => c) F t); last exact: cF.
  exact: cvg_cst.
have csum : continuous (fun t : line => (c*F t+G t : line)).
  move=> t; exact (@continuousD R R^o line _ G t (cL t) (cG t)).
have radial (t : R) : D (fun s => f (s*:x)) t (L (t*:x) x).
  have dt : has_norm_differential N abs setT f (t*:x) (L (t*:x)).
    exact (norm_class_one_differential df I).
  have limit := norm_differential_directional_limit GN GA dt x.
  move=> eps ep; have [r [rp bound]] := limit eps ep.
  exists r; split=> // h hh; rewrite scalerDl mulrC.
  exact (bound _ hh).
have step t (_ : 1 <= t <= 2) : D J t (c*F t + G t).
  rewrite /F /G mulrA.
  exact (real_curve_derivative_product (real_curve_power_actual_derivative t k.+1) (radial t)).
have total := @aer_contact_primitive_value R _ J 1 2 ltr01 (ltac:(by lra)) csum step.
rewrite (@aer_contact_action_add R line _ _ _ act _ _ cL cG)
  (@aer_contact_action_scale R line _ _ _ act c _ cF) /J zero mulr0 expr1n scale1r
  mul1r sub0r in total.
exact total.
Qed.
End InwardRayIntegral.
