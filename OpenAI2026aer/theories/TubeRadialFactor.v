(** OpenAI (2026), Lemma 8.2, blueprint in:new-variables.
    Measurability at the central fibre of the tube. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds AllardImageVarifoldMaps.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import NearestTube CountIntegral.
From Federer Require Import HomInner HomSpaceTopology InnerNormedTopology NormClassZeroTopology
  FiniteNormEquivalence EuclideanHomOperator NormMetric NormRegularity.
From Allard Require Import AllardFiniteTangentProjector AllardFiniteTangentProjectorClass
  AllardProjectionContinuity.
From OpenAI2026aer Require Import TiltBlock ShapeTrace.

From Federer Require Import InnerProductUP InnerProductLaws TopologicalProductMaps
  NormDifferentialLinear Bilinear.
From OpenAI2026aer Require Import RadialProjection.

From mathcomp Require Import constructive_ereal ereal.
From Federer Require Import MeasureUP MeasureBasic BorelRegularMeasureUP
  RadonBorelRegularity MeasurableFunctionUP PartialFunctionUP PartialFunctionBasic.
From Allard Require Import AllardLocalVarifolds AllardCompactnessStatement.
From OpenAI2026aer Require Import BaseDistance ProjectionMass BorelJacobian
  RadialContinuity RadialMeasurability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TubeRadialFactor.
Variable R : realType.
Local Notation line := (real_line_metric R).
Variable n : nat.
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Variable m : nat.
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation T := (fun z : L => (set_val (inc z).2 : Hom E E)).
Variables (S : set X) (k : R).
Local Notation P := (@federer1959_nearest_point R n (closure S)).
Variables (W : set X) (s rho : X -> R) (u : X -> E).
Hypotheses (tube : @aer_nearest_tube R n m S U k)
  (dist : @aer_base_distance R n U m S W s rho u).
Variable F : E -> Hom E E.
Local Notation bdist := (fun x : X => rho (P x)).
Local Notation v := (fun x : X => F x (u (P x))).
Local Notation A0 := (fun x : X => bdist x *: v x).
Local Notation Y0 := (fun z : L => (A0 (pos z) : X)).
Variable Y : E -> Hom E E.
Hypothesis dy : is_norm_class_one_field N N U A0 Y.
Local Notation h := (fun z : L => aer_radial_factor (inc z).2 (v (pos z))).
Local Notation b := (fun z : L => aer_radial_defect (inc z).2 (v (pos z))).

(** Source for [aer_tube_half_gradient_continuous]: blueprint in:frequency,
    eq:in:variables. Pull the half gradient of the squared distance back
    to the bundle. *)
Lemma aer_tube_half_gradient_continuous : continuous Y0.
Proof.
move=> z.
move=> A ha; exact (@aer_position_continuous R n m U z _
  (@aer_class_one_continuous_at R n U A0 Y dy (pos z) (set_valP z) A ha)).
Qed.

(** Source for [aer_tube_radial_defect_continuous]: blueprint in:new-variables,
    eq:in:variables. The weight of the radial defect contains the
    square of the base distance. *)
Lemma aer_tube_radial_defect_continuous :
  continuous (fun z : L => ((bdist (pos z))^+2*b z : line)).
Proof.
have eqn : (fun z : L => (bdist (pos z))^+2*b z) =
    (fun z : L => aer_radial_defect (inc z).2 (Y0 z)).
  by apply: funext=> z; rewrite aer_radial_defect_scale.
rewrite eqn; exact (aer_bundle_radial_defect aer_tube_half_gradient_continuous).
Qed.

(** Source for [aer_tube_factor_measurable]: blueprint in:new-variables,
    eq:in:variables. On the central fibre both radial vectors vanish. *)
Theorem aer_tube_factor_measurable (V : set L -> \bar R) :
  allard_local_varifold V ->
  is_measure_measurable_function V (partial_function_total (h : L -> line)).
Proof.
move=> var.
have eqn : h = (fun z : L => aer_radial_factor (inc z).2 (Y0 z)).
  apply: funext=> z; symmetry; apply: aer_radial_factor_scale=> zero.
  have sp := @aer_tube_range R n m S U k tube (pos z) (set_valP z).
  have wp := aer_distance_domain dist (set_valP z).
  case: (aer_distance_unit dist sp wp)=> [[_ ->]|[pos0 _]].
  - exact: lin0 (hom_linear _).
  by rewrite zero ltxx in pos0.
rewrite eqn.
exact (aer_bundle_factor_measurable aer_tube_half_gradient_continuous
  var.1 (radon_borel_regular var.1 var.2)).
Qed.

End TubeRadialFactor.
