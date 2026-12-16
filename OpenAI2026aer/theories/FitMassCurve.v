(** OpenAI (2026), Lemma 7.1. Differentiation of a dilated horizontal test *)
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

From Federer Require Import EuclideanCoordinateTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitMassCurve.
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

Variables (f : V -> R) (L : V -> H).
Hypothesis df : is_norm_class_one_field N abs setT f L.


(** Source for [aer_fit_dilation_divergence]: blueprint ce:fit.
    This is the divergence of the radial field multiplied
    by the test. *)
Definition aer_fit_dilation_divergence (x : V) := m%:R*f x+L x x.
Local Notation g := aer_fit_dilation_divergence.

(** Source for [aer_fit_dilation_continuous]: blueprint ce:fit.
    Expand the radial derivative in fixed coordinate
    directions to see its continuity. *)
Lemma aer_fit_dilation_continuous : continuous (g : X -> line).
Proof.
have eqn x : L x x = \sum_(i<m) x i*L x (e i).
  rewrite -{2}(euclidean_coordinate_expansion x).
  elim/big_rec2: _=> [|i a b _ ih].
  - by rewrite (lin0 (hom_linear _)).
  by rewrite (linD (hom_linear _)) (linZ (hom_linear _)) ih.
have cont : continuous (fun x : X => (L x x : line)).
  have same : (fun x : X => L x x) = (fun x : X => \sum_(i<m) x i*L x (e i))
    by apply: funext.
  rewrite same; change (continuous (fun x : X => (\sum_(i<m) x i*L x (e i) : R^o))).
  apply: continuous_big; first exact: add_continuous.
  move=> i _ x; exact (@continuousM R X (fun x => x i) (fun x => L x (e i)) x
    (@euclidean_coordinate_continuous R m i x)
    (@aer_inward_direction_continuous R m f L df (e i) x)).
have cf x := @aer_scalar_continuous_at R m setT f x (norm_class_one_zero df) I.
have cm : continuous (fun x : X => (m%:R*f x : line)).
  move=> x; have ck := @cst_continuous X line (m%:R:R) x.
  exact (@continuousM R X (fun _ => m%:R) f x ck (cf x)).
move=> x; exact (@continuousD R R^o X _ _ x (cm x) (cont x)).
Qed.

(** Source for [aer_fit_dilation_derivative]: blueprint ce:fit.
    Differentiate in reciprocal radius, keeping the base
    point fixed. *)
Lemma aer_fit_dilation_derivative x t :
  (0 < m)%N ->
  D (fun s => s^+m*f (s*:x)) t (t^+m.-1*g (t*:x)).
Proof.
move=> mp.
have radial : D (fun s => f (s*:x)) t (L (t*:x) x).
  have dt : has_norm_differential N abs setT f (t*:x) (L (t*:x))
    := norm_class_one_differential df I.
  have limit := norm_differential_directional_limit GN GA dt x.
  move=> eps ep; have [r [rp bound]] := limit eps ep.
  exists r; split=> // h hh; rewrite scalerDl mulrC.
  exact (bound _ hh).
have eqn : t^+m.-1*g (t*:x) = m%:R*t^+m.-1*f (t*:x)+t^+m*L (t*:x) x.
  rewrite /g (linZ (hom_linear _)).
  have power : t^+m = t*t^+m.-1 by rewrite -exprS prednK.
  change (t^+m.-1*(m%:R*f (t*:x)+t*L (t*:x) x) =
    m%:R*t^+m.-1*f (t*:x)+t^+m*L (t*:x) x).
  rewrite power; ring.
rewrite eqn; exact (real_curve_derivative_product (real_curve_power_actual_derivative t m) radial).
Qed.

Variable Y : topologicalType.
Variable h : Y -> X.
Hypothesis ch : continuous h.

(** Source for [aer_fit_dilation_family]: blueprint ce:fit.
    Both integrands are jointly continuous in position and
    reciprocal radius. *)
Theorem aer_fit_dilation_family :
  continuous (fun p : Y * line => (p.2^+m*f (p.2*:h p.1) : line)) /\
  continuous (fun p : Y * line => (p.2^+m.-1*g (p.2*:h p.1) : line)).
Proof.
have first : continuous (fun p : Y * line => h p.1).
  by move=> p; exact (continuous_comp (@first_projection_continuous Y line p) (@ch p.1)).
have pair := topological_pair_continuous (@second_projection_continuous Y line) first.
have cf : continuous (f : X -> line)
  by move=> x; exact (@aer_scalar_continuous_at R m setT f x (norm_class_one_zero df) I).
split=> p.
- exact (continuous_comp (pair p) (@aer_inward_ray_continuous R m m f cf _)).
exact (continuous_comp (pair p) (@aer_inward_ray_continuous R m m.-1 g aer_fit_dilation_continuous _)).
Qed.
End FitMassCurve.
