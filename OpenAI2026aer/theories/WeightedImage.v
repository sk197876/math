(** OpenAI (2026), Lemma 2.3(4), blueprint st:measures.
    Push forward the measure with a continuous nonnegative density. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology lra.
From Federer Require Import RealMetricBackground ExtendedRealOrderTopology PartialFunctionUP
  PartialFunctionBasic PartialFunctionPrecomposition MeasureUP MeasureBasic MeasurePushforward
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasurableFunctionUP SummableRealFunctionUP CharacteristicFunctionUP
  CharacteristicFunctionSealed BVCurveMeasurable BorelFunctionUP BorelFunctionBasic
  MeasurableRealEmbedding.
From mathcomp Require Import normedtype.
From Federer Require Import SummableRealArithmetic MeasureIntegralAlmostEquality
  PushforwardIntegral StieltjesDistributionFunction BoundedSubsetSummability
  MeasurableGraphEquivalence RadonBorelRegularity MeasurableTotalBasic
  BorelRegularMeasureUP.

From Federer Require Import MeasureDensity RealFiniteDensityIntegral
  PartialExtendedOrderLoci CompactMaximum BorelFiniteRealProduct
  RealTotalCharacteristicBounds.
From Federer Require Import MeasureSupport RadonMeasureUP RadonSupport TopologicalBorel.
From Federer Require Import PushforwardMeasurableSets MeasureFiniteCharacteristicIntegral
  MeasureIntegralUniqueness CharacteristicBorel.
From OpenAI2026aer Require Import RealIntegrals.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedImage.
Variables (R : realType) (X Y : topologicalType) (mu : set X -> \bar R).
Hypotheses (hm : is_measure mu) (rad : is_radon_measure mu).
Variable p : X -> Y.
Hypothesis cp : continuous p.
Local Notation line := (real_line_metric R).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variable w : X -> line.
Hypotheses (w0 : forall x, 0 <= w x) (cw : continuous w).
Local Notation W := (measure_with_density mu (real_total_integrand w)).
Local Notation D := (measure_pushforward p W).

(** Source for [aer_weighted_image_measure]: blueprint st:measures,
    eq:st:measures. Use Federer (1969), 2.4.10, p. 85. *)
Lemma aer_weighted_image_measure : is_measure D.
Proof.
apply: measure_pushforward_is_measure.
exact: (measure_with_density_is_measure hm (real_total_nonnegative_almost hm w0)).
Qed.

(** Source for [aer_borel_real_integrand]: blueprint st:measures.
    A real Borel function is measurable for the Radon measure. *)
Lemma aer_borel_real_integrand (f : X -> line) :
  is_borel_function f -> is_measure_measurable_function mu (real_total_integrand f).
Proof.
move=> bf.
have mf := borel_map_measure_measurable hm (radon_borel_regular hm rad) bf.
apply: (measurable_function_graph_equivalent _ (measurable_total_real_embedding hm mf)).
by move=> x y; rewrite real_total_integrand_graph.
Qed.

(** Source for [aer_weighted_image_integral]: blueprint st:measures,
    eq:st:measures. Combine Federer (1969), 2.4.10, p. 85,
    and 2.4.18(1), p. 90. *)
Lemma aer_weighted_image_integral (g : Y -> line) a :
  is_borel_function g -> int mu (fun x => g (p x) * w x) a -> int D g a.
Proof.
move=> bg hi.
have pos := real_total_nonnegative_almost hm w0.
have bw := aer_borel_real_integrand (continuous_borel_function cw).
have b := aer_borel_real_integrand (borel_function_composition (continuous_borel_function cp) bg).
have i := (@real_finite_density_integral_iff R X mu W hm w (g \o p)
  (measure_with_density_laws mu _) bw pos b _).2 hi.
exact (@aer_real_pushforward R X W (measure_with_density_is_measure hm pos) Y p g a i).
Qed.
Variable K : set X.
Hypothesis ck : compact K.

(** Source for [aer_compact_weight_bound]: blueprint st:measures.
    Use compactness only above the support of the base test. *)
Lemma aer_compact_weight_bound :
  exists M, 0 <= M /\ forall x, K x -> w x <= M.
Proof.
case: (pselect (K !=set0))=> ne.
- have [x [kx upper]] := @continuous_compact_maximum R X K w ne ck cw.
  by exists (w x); split=> //; exact: w0.
exists 0; split=> // x kx; exfalso; apply: ne; by exists x.
Qed.

(** Source for [aer_weighted_test]: blueprint st:measures,
    eq:st:measures. A compact subset K of the domain contains
    the part of the support above the nonzero set of g. *)
Theorem aer_weighted_test (g : Y -> line) (C : R) :
  is_borel_function g -> 0 <= C -> (forall y, `|g y| <= C) ->
  (forall x, measure_support mu x -> g (p x) != 0 -> K x) ->
  exists a : R, int mu (fun x => g (p x) * w x) a /\ int D g a.
Proof.
move=> bg c0 high inside.
have [M [m0 bound]] := aer_compact_weight_bound.
have law := @CharacteristicFunction.laws R X K.
have mk := radon_compact_measurable hm rad ck.
have fk := radon_compact_finite rad ck.
have mf := aer_borel_real_integrand (borel_finite_real_product
  (borel_function_composition (continuous_borel_function cp) bg)
  (continuous_borel_function cw)).
suff sum : summable_real_functions mu (fun x => g (p x) * w x).
  have [a hi] := sum; exists a; split=> //; exact: aer_weighted_image_integral bg hi.
apply: (@bounded_supported_partial_summable R X mu _ K _ (C*M)
  hm mk fk law (mulr_ge0 c0 m0) mf).
apply: (@measure_almost_everywhere_mono R X mu hm (measure_support mu) _ _
  (radon_support_complement_null hm rad))=> x sx.
exists (g (p x) * w x); split; first by apply/real_total_integrand_graph.
case: (pselect (K x))=> kx.
- rewrite (characteristic_on_set law kx) mulr1 normrM (ger0_norm (w0 x)).
  exact: (ler_pM (normr_ge0 _) (w0 x) (high _) (bound _ kx)).
have gx : g (p x) = 0 by case: (eqVneq (g (p x)) 0)=> // nz; exfalso; exact: kx (inside x sx nz).
by rewrite gx mul0r normr0 (characteristic_off_set law kx) mulr0.
Qed.
(** Source for [aer_characteristic_integral]: Federer (1969),
    2.4.5, p. 83, used in blueprint lt:jacobian, item:lt:jac:compare. *)
Lemma aer_characteristic_integral (B : set X) :
  measure_measurable mu B ->
  is_measure_integral mu (real_total_integrand (@CharacteristicFunction.value R X B)) (mu B).
Proof.
move=> mb.
have h := @measure_positive_characteristic_integral R X mu hm B _ 1
  (@CharacteristicFunction.laws R X B) mb ltr01.
have eqn : (fun x => (1 * @CharacteristicFunction.value R X B x : line)) =
    @CharacteristicFunction.value R X B by apply: funext=> x; rewrite mul1r.
by rewrite eqn mul1e in h.
Qed.

(** Source for [aer_weighted_image_borel]: blueprint st:measures.
    Borel sets are measurable for the weighted image. *)
Lemma aer_weighted_image_borel (B : set Y) :
  borel_set B -> measure_measurable D B.
Proof.
move=> bb; apply: pushforward_measurable_from_preimage.
apply: (measure_with_density_measurable hm (real_total_nonnegative_almost hm w0)).
apply: (borel_regular_borel_measurable hm (radon_borel_regular hm rad)).
exact: (borel_function_preimage (continuous_borel_function cp) bb).
Qed.
End WeightedImage.
