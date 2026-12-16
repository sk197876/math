(** OpenAI (2026), Lemma 2.4. Integration with respect to the
    product of Lebesgue measure and a finite Borel measure. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import RealMetricBackground MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic FiniteSignedRealIntegral
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureCharacteristicIntegral.

From Federer Require Import EuclideanBallVolume EuclideanClosedBallVolume
  EuclideanLebesgueDimensions BorelRegularMeasureUP TopologicalBorel
  EuclideanClosedBallCompact.
From Federer Require Import MeasureIntegralUniqueness.
From Federer Require Import MeasureIntegralGraphEquivalence MeasureNonnegativeIntegral
  MeasureAlmostUP MeasureAlmostBasic ExtendedRealOrderTopology PartialFunctionUP
  PartialFunctionBasic PartialExtendedOrderLoci ProductFunctionFubini ProductMeasure
  PartialProductSections ParameterizedIntegral ParameterizedIntegralLaws
  CountablyMeasurableFunctions CountablyMeasurableUP
  BorelFunctionUP BorelFunctionBasic MeasureSplit.
From Federer Require Import EuclideanLebesgueHaar CountableBorelProduct
  CountablyMeasurableBasic CountablyMeasurableUP CountablyMeasurableFunctions
  LebesgueProductIntegrands RealMetricBackground ExtendedRealOrderTopology ProductMeasure
  PartialFunctionBasic PartialFunctionPreimages MeasurableGraphEquivalence
  MeasureUP MeasureAlmostBasic MeasurableFunctionUP MeasurableRealEmbedding
  SummableRealFunctionUP.
From OpenAI2026aer Require Import PotentialMeasure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PotentialFubini.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Local Notation V := (R_n R m).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation mv := (euclidean_lebesgue_is_measure R m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation int f b := (is_measure_integral vol (real_total_integrand f) b%:E).
Local Notation integral mu f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Local Notation L := (2 * (m%:R * omega)).
Local Notation meas := (aer_finite_measure R m).
Local Notation mu := (@aer_measure_value R m).
Variable P : meas.
Local Notation nu := (mu P).
Local Notation mn := (aer_measure_law P).
Local Notation bn := (aer_measure_regular P).
Local Notation line := (real_line_metric R).
Local Notation borel f := (@is_borel_function X [the topologicalType of line] f).
Local Notation prod := [the topologicalType of (X*X)%type].
Local Notation mul_int := (product_measure mv mn).

(** Source for [aer_borel_product]: blueprint eq:lt:new-potential-bounds
    and Federer 2.6.2(4), p. 115. Countable measurability follows
    from the countable Euclidean base and finiteness of the
    second factor. *)
Lemma aer_borel_product (f : prod -> line) :
  is_borel_function f ->
  is_countably_measure_measurable_function mul_int (0%E : extended_real_line R)
    (real_total_integrand f).
Proof.
move=> bf.
have base := euclidean_countable_open_base R m.
have fin : (nu setT < +oo)%E by rewrite (aer_mass_value P) ltry.
have cn := finite_measurable_set_countably_measurable (measure_measurable_whole mn) fin.
have [_ [br whole]] := @countable_borel_product_background R X X vol nu mv mn
  base base (euclidean_lebesgue_borel_regular R m) bn
  (euclidean_lebesgue_countably_measurable R m) cn.
have mp := product_measure_is_measure mv mn.
have mf : is_measure_measurable_function mul_int (partial_function_total f).
  constructor.
  - rewrite partial_function_total_domain; exact: measure_almost_everywhere_true mp.
  move=> A ba; rewrite partial_function_total_preimage.
  exact (borel_regular_borel_measurable mp br (bf A ba)).
apply: (@countably_measurable_function_on_countable_source R
  [the choiceType of (X*X)%type] (extended_real_line R) _ mp 0%E _
  (@extended_real_zero_closed R) whole).
apply: (measurable_function_graph_equivalent _ (measurable_total_real_embedding mp mf))=> x z.
by rewrite real_total_integrand_graph.
Qed.

(** Source for [aer_positive_fubini]: blueprint eq:lt:new-potential-bounds
    and Federer 2.6.2(4), p. 115. The sections are specified
    everywhere by their finite integrals. *)
Theorem aer_positive_fubini (F : X -> X -> R) (u v : X -> R) (a : R) :
  is_borel_function (fun p : prod => (F p.1 p.2 : line)) ->
  (forall x y, 0 <= F x y) ->
  (forall x, integral nu (F x) (u x)) ->
  (forall y, int (fun x => F x y) (v y)) ->
  integral nu v a -> int u a.
Proof.
move=> bf nn ui vi tot.
pose f := real_total_integrand (fun p : prod => F p.1 p.2).
have cf := aer_borel_product bf.
have mp := product_measure_is_measure mv mn.
have pos : measure_almost_everywhere mul_int (partial_extended_nonnegative_locus f).
  apply: (measure_almost_everywhere_mono mp _ (measure_almost_everywhere_true mp)).
  move=> [x y] _; exists (F x y)%:E; split.
  - by apply/real_total_integrand_graph.
  by rewrite lee_fin nn.
have [e fi] := nonnegative_measurable_function_integrable mp
  (countably_measurable_function_measurable cf) pos.
have [left right] := @product_function_fubini R X X vol nu mv mn f e fi cf.
have vert x : is_measure_integral nu (partial_product_vertical_section f x) (u x)%:E.
  apply: (measure_integral_graph_equivalent _ (ui x))=> y z.
  change (partial_function_graph (real_total_integrand (F x)) y z <->
    partial_function_graph f (x,y) z).
  by rewrite /f !real_total_integrand_graph.
have hor y : is_measure_integral vol (partial_product_horizontal_section f y) (v y)%:E.
  apply: (measure_integral_graph_equivalent _ (vi y))=> x z.
  change (partial_function_graph (real_total_integrand (fun t => F t y)) x z <->
    partial_function_graph f (x,y) z).
  by rewrite /f !real_total_integrand_graph.
have eqv : is_measure_integral nu
    (parameterized_integral vol (partial_product_horizontal_section f)) a%:E.
  apply: (measure_integral_graph_equivalent _ tot)=> y z.
  rewrite real_total_integrand_graph parameterized_integral_specification.
  split; first by move=> <-.
  by move=> hz; exact (measure_integral_unique (hor y) hz).
rewrite (measure_integral_unique right eqv) in left.
apply: (measure_integral_graph_equivalent _ left)=> x z.
rewrite real_total_integrand_graph parameterized_integral_specification.
split; last by move=> <-.
by move=> hz; exact (measure_integral_unique (vert x) hz).
Qed.

End PotentialFubini.
