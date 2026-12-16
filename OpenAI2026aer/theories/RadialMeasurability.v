(** OpenAI (2026), Lemma 8.2, blueprint in:new-variables.
    Measurability of the radial factor on the Grassmann bundle. *)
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
  BorelFunctionUP BorelFunctionBasic TopologicalBorel MeasurableFunctionUP
  PartialFunctionUP PartialFunctionBasic TotalScalarMeasurability.
From OpenAI2026aer Require Import MassLinear CutMoments RadialContinuity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialQuotient.
Variables (R : realType) (X : topologicalType).
Local Notation line := (real_line_metric R).
Variable mu : set X -> \bar R.
Hypotheses (mm : is_measure mu) (br : is_borel_regular_measure mu).
Local Notation measurable f :=
  (is_measure_measurable_function mu (partial_function_total (f : X -> line))).

(** Source for [aer_radial_quotient_measurable]: blueprint in:new-variables,
    eq:in:variables. Extend the quotient by zero from the open set on
    which the denominator differs from zero. *)
Lemma aer_radial_quotient_measurable (b q : X -> line) :
  continuous b -> continuous q -> measurable (fun z => 1-b z/q z).
Proof.
move=> cb cq.
pose O := [set z | q z != 0].
have oo : open O := (continuousP _).1 cq _ (@open_neq R 0).
have mo := borel_regular_borel_measurable mm br (open_borel_set oo).
have c : {within O, continuous (fun z => (b z/q z : line))}.
  apply: continuous_in_subspaceT=> z oz.
  change ((fun w => (b w/q w : R^o)) @ nbhs z --> (b z/q z : R^o)).
  apply: cvgM; first exact (cb z).
  apply: cvgV; first exact (set_mem oz).
  exact (cq z).
have cut : aer_restricted_real O (fun z => b z/q z) = (fun z => b z/q z).
  apply: funext=> z; rewrite /aer_restricted_real.
  case: asboolP=> //; rewrite /O /mkset=> /negP /negbNE /eqP ->.
  by rewrite invr0 mulr0.
have meas := aer_cut_measurable mm br mo c.
rewrite cut in meas.
apply: (@total_scalar_real_measurable R X mu mm).
apply: (@total_scalar_continuous_operation R X mu mm (fun z => b z/q z)
  (fun r => 1-r) _ (real_total_scalar_measurable mm meas)).
change (continuous (fun r : R^o => 1-r)).
by move=> r; apply: cvgB; [exact: cvg_cst | exact: cvg_id].
Qed.

End RadialQuotient.

Section RadialMeasurability.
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
Local Notation G := (projection_grassmann R n m).
Local Notation HN := (inner_metric_space
  (hom_inner_productP hB hB (@coordinate_basisP R n))).
Variable Y : L -> X.
Hypothesis cy : continuous Y.
Variable V : set L -> \bar R.

(** Source for [aer_bundle_factor_measurable]: blueprint in:new-variables,
    eq:in:variables. Apply the quotient lemma with the squared length
    of the normal projection as numerator. *)
Lemma aer_bundle_factor_measurable :
  is_measure V -> is_borel_regular_measure V ->
  is_measure_measurable_function V (partial_function_total
    (fun z : L => (aer_radial_factor (inc z).2 (Y z) : line))).
Proof.
move=> mm br.
exact (aer_radial_quotient_measurable mm br
  (aer_bundle_radial_defect cy) (aer_bundle_square cy)).
Qed.

End RadialMeasurability.
