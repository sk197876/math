(** O'Neil (1963), Definition 1.3 and Lemma 1.5. The ordinary
    Euclidean product and its sections are measurable when both
    factors are Borel. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology pseudometric_normed_Zmodule normed_module.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNormedTopology
  EuclideanLebesgueDimensions RealMetricBackground BorelFunctionUP BorelFunctionBasic
  BorelFiniteRealProduct BorelRegularMeasureUP EllipticProductMeasurability
  TopologicalProductMaps MeasureUP MeasureAlmostUP MeasureAlmostBasic CountablyMeasurableUP
  MeasurableFunctionUP MeasurableRealEmbedding MeasurableGraphEquivalence
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages
  SummableRealFunctionUP ProductMeasure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EuclideanConvolutionBorel.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation E := (inner_metric_space IP).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation nu := (product_measure LM LM).
Local Notation Y := (real_line_metric R).

Lemma oneil_1_3_borel_real_integrand (z : E -> Y) :
  is_borel_function z -> is_measure_measurable_function Leb (real_total_integrand z).
Proof.
move=> borel_z.
have measured_z : is_measure_measurable_function Leb (partial_function_total z).
  constructor.
  - by rewrite partial_function_total_domain; exact: measure_almost_everywhere_true LM.
  move=> U U_open; rewrite partial_function_total_preimage.
  exact: (borel_regular_borel_measurable LM (euclidean_lebesgue_borel_regular R m) (borel_z U U_open)).
have embedding := measurable_total_real_embedding LM measured_z.
apply: (measurable_function_graph_equivalent _ embedding)=> x u.
by rewrite real_total_integrand_graph.
Qed.

Lemma oneil_1_3_borel_convolution_joint (f g : E -> Y) :
  is_borel_function f -> is_borel_function g ->
  is_measure_measurable_function nu (real_total_integrand (fun p : E*E => f p.2*g (p.1-p.2))).
Proof.
move=> borel_f borel_g.
have difference : continuous (fun p : E*E => (p.1-p.2 : E)).
  by move=> p; apply: cvgB; [exact: cvg_fst|exact: cvg_snd].
have second : continuous (fun p : E*E => p.2).
  exact: second_projection_continuous.
have left := borel_function_composition (continuous_borel_function second) borel_f.
have right := borel_function_composition (continuous_borel_function difference) borel_g.
have integrand := @borel_finite_real_product R [the topologicalType of (E*E)%type] _ _ left right.
exact: (countably_measurable_function_measurable (@elliptic_borel_product_integrand R m _ integrand)).
Qed.

Lemma oneil_1_3_borel_convolution_section (f g : E -> Y) (x : E) :
  is_borel_function f -> is_borel_function g ->
  is_measure_measurable_function Leb (real_total_integrand (fun y : E => f y*g (x-y))).
Proof.
move=> borel_f borel_g.
have difference : continuous (fun y : E => (x-y : E)).
  move=> y.
  apply: (@continuousB R E E (fun _ => x) id y).
  - exact: (@cst_continuous E E x y).
  exact: cvg_id.
have right := borel_function_composition (continuous_borel_function difference) borel_g.
exact: oneil_1_3_borel_real_integrand (@borel_finite_real_product R E _ _ borel_f right).
Qed.

End EuclideanConvolutionBorel.
