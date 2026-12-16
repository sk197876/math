(** OpenAI (2026), Lemma 8.1. Summation over the projected measures. *)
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
From OpenAI2026aer Require Import RealIntegrals WeightedImage ConfigurationSum.
From Federer Require Import LatticeL1ApproximationLaws.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardImageSum.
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
Variable K : set X.
Hypothesis ck : compact K.
Variables (k : nat) (b : 'I_k -> R) (g : X -> R) (C E : R).
Hypothesis total : int mu (fun x => g x*w x) E.


(** Source for [aer_inward_image_sum]: blueprint eq:in:bulkvariation
    and eq:in:bulksigned. Compare the finite sum before projecting.
    The same argument applies to the two nonnegative densities. *)
Theorem aer_inward_image_sum (f : 'I_k -> Y -> R) :
  (forall i, is_borel_function (f i : Y -> line)) ->
  (forall i y, 0 <= f i y <= 1) ->
  (forall i x, measure_support mu x -> f i (p x) != 0 -> K x) ->
  (forall x, \sum_i b i*f i (p x) <= C*g x) ->
  exists a : 'I_k -> R,
    (forall i, 0 <= a i /\ int D (f i) (a i)) /\
    (\sum_i b i*a i) <= C*E.
Proof.
move=> borel span keep upper.
have cap i y : `|f i y| <= 1 by have [nn hi] := andP (span i y); rewrite ger0_norm.
have [a all] := choice (fun i => @aer_weighted_test R X Y mu hm rad p cp w w0 cw K ck
  (f i) 1 (borel i) ler01 (cap i) (keep i)).
exists a; split.
- move=> i; split; last exact (all i).2.
  apply: (real_total_integral_le hm (real_total_zero_integral hm) (all i).1)=> x.
  exact (mulr_ge0 (andP (span i _)).1 (w0 x)).
have sum := @aer_integral_finite_sum R X mu hm k
  (fun i x => b i*(f i (p x)*w x)) (fun i => b i*a i)
  (fun i => @real_total_integral_scale R X mu hm _ _ (b i) (all i).1).
apply: (real_total_integral_le hm sum (@real_total_integral_scale R X mu hm _ _ C total))=> x.
under eq_bigr do rewrite mulrA.
by rewrite -mulr_suml mulrA; exact (ler_wpM2r (w0 x) (upper x)).
Qed.

Local Notation chi := (@CharacteristicFunction.value R Y).
Local Notation law := (@CharacteristicFunction.laws R Y).

(** Source for [aer_inward_image_cover]: blueprint eq:in:bulkvariation.
    For the enlarged balls the tests are characteristic functions.
    The integral identities in particular give finite masses. *)
Theorem aer_inward_image_cover (B : 'I_k -> set Y) :
  (forall i, borel_set (B i)) ->
  (forall i x, measure_support mu x -> B i (p x) -> K x) ->
  (forall x, \sum_i b i*chi (B i) (p x) <= C*g x) ->
  exists a : 'I_k -> R,
    (forall i, 0 <= a i /\ D (B i) = (a i)%:E) /\
    (\sum_i b i*a i) <= C*E.
Proof.
move=> borel keep upper.
have span i y : 0 <= chi (B i) y <= 1.
  case: (pselect (B i y))=> by0.
  - by rewrite (characteristic_on_set (law _) by0) ler01 lexx.
  by rewrite (characteristic_off_set (law _) by0) ler01 lexx.
have where0 i x (sx : measure_support mu x) (nz : chi (B i) (p x) != 0) : K x.
  apply: (keep i _ sx); case: (pselect (B i (p x)))=> // out.
  by rewrite (characteristic_off_set (law _) out) eqxx in nz.
have [a [all bound]] := @aer_inward_image_sum (fun i => chi (B i))
  (fun i => (@borel_iff_characteristic_borel R Y _).1 (borel i)) span where0 upper.
exists a; split=> // i; split; first exact (all i).1.
have md := @aer_weighted_image_measure R X Y mu hm p w w0.
have mb := @aer_weighted_image_borel R X Y mu hm rad p cp w w0 _ (borel i).
exact (measure_integral_unique (aer_characteristic_integral md mb) (all i).2).
Qed.
End InwardImageSum.
