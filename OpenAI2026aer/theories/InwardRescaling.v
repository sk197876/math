(** OpenAI (2026), Lemma 8.1. The integral along rays. *)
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
From OpenAI2026aer Require Import BundleCut.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardRescaling.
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


(** Source for [aer_inward_rescaling]: blueprint eq:in:radialfield.
    Dilation depends continuously on both its arguments. *)
Lemma aer_inward_rescaling (Y : topologicalType) (a : Y -> line) (x : Y -> X) :
  continuous a -> continuous x -> continuous (fun y => (a y *: x y : X)).
Proof.
move=> ca cx.
have norm : continuous (fun y => (x y : real_norm_metric_space GN)).
  move=> y; exact (continuous_comp (cx y) (@euclidean_distribution_inner_to_norm R m (x y))).
have pair := topological_pair_continuous ca norm.
move=> y; exact (continuous_comp (continuous_comp (pair y)
  (@real_norm_metric_joint_scale_continuous R V N GN _))
  (@euclidean_distribution_norm_to_inner R m _)).
Qed.

(** Source for [aer_inward_path]: blueprint eq:in:radialfield.
    Use the affine line through a fixed base point when passing
    a directional derivative under the integral. *)
Lemma aer_inward_path (x v : V) :
  continuous (fun t : line => (x+t*:v : X)).
Proof.
have cv : continuous (fun _ : line => (v : X)) by move=> y; exact: cvg_cst.
have ct := @aer_inward_rescaling line (fun t => t) _ (fun t => cvg_id) cv.
have pt : continuous (fun t : line => (t*:v : real_norm_metric_space GN)).
  move=> y; exact (continuous_comp (ct y) (@euclidean_distribution_inner_to_norm R m _)).
have px : continuous (fun _ : line => (x : real_norm_metric_space GN)).
  by move=> y; exact: cvg_cst.
have pair := topological_pair_continuous px pt.
move=> y; exact (continuous_comp (continuous_comp (pair y)
  (@real_norm_metric_add_continuous R V N GN _))
  (@euclidean_distribution_norm_to_inner R m _)).
Qed.

(** Source for [aer_inward_ray_continuous]: blueprint eq:in:radialfield.
    Integrate over dilations between one and two. The variable
    upper endpoint is removed by extending the source by zero. *)
Lemma aer_inward_ray_continuous (k : nat) (f : X -> line) :
  continuous f -> continuous (fun p : line * X => (p.1^+k * f (p.1 *: p.2) : line)).
Proof.
move=> cf.
have first := @first_projection_continuous line X.
have scale := aer_inward_rescaling first (@second_projection_continuous line X).
move=> p.
exact (@continuousM R [the topologicalType of (line * X)%type]
  (fun z => z.1^+k) (fun z => f (z.1 *: z.2)) p
  (continuous_comp (first p) (@real_integral_power_continuous R k _))
  (continuous_comp (scale p) (cf _))).
Qed.
End InwardRescaling.
