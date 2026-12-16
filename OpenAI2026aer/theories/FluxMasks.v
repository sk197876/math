(** OpenAI (2026), Lemma 6.2. The tilt on a Borel subset of the cube. *)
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
From OpenAI2026aer Require Import RealIntegrals WeightedImage.


Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxMasks.
Variables (R : realType) (X : topologicalType) (mu : set X -> \bar R).
Hypotheses (hm : is_measure mu) (rad : is_radon_measure mu).
Local Notation line := (real_line_metric R).
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation law := (@CharacteristicFunction.laws R X).
Variable w : X -> line.
Hypotheses (w0 : forall x, 0 <= w x) (cw : continuous w).
Local Notation D := (measure_with_density mu (real_total_integrand w)).

(** Source for [aer_flux_mask]: blueprint eq:pk:flux-upper.
    Represent the mass of a Borel portion of the cube
    by an integral over the whole varifold. *)
Lemma aer_flux_mask (H : set X) :
    borel_set H ->
    is_measure_integral mu (real_total_integrand (fun x => chi H x* w x)) (D H).
Proof.
move=> bh.
have pos := real_total_nonnegative_almost hm w0.
have bw := @aer_borel_real_integrand R X mu hm rad w (continuous_borel_function cw).
have bi := @aer_borel_real_integrand R X mu hm rad _
  ((@borel_iff_characteristic_borel R X H).1 bh).
apply: (@real_finite_density_integral_iff R X mu D hm w (chi H)
  (measure_with_density_laws mu _) bw pos bi _).1.
exact (@aer_characteristic_integral R X D (measure_with_density_is_measure hm pos)
  H (measure_with_density_measurable hm pos
    (borel_regular_borel_measurable hm (radon_borel_regular hm rad) bh))).
Qed.

(** Source for [aer_flux_mask_scaled]: blueprint eq:pk:flux-upper.
    The price a is the reciprocal of the change in
    volume. Carry out this normalisation only once. *)
Theorem aer_flux_mask_scaled (H : set X) (a : R) :
    borel_set H -> 0 < a -> (D H < +oo)%E ->
    exists v, [ /\ (a%:E * D H)%E = v%:E,
      int (fun x => a*(chi H x* w x)) v & 0 <= v ].
Proof.
move=> bh ap finite.
have md := measure_with_density_is_measure hm (real_total_nonnegative_almost hm w0).
have fin : D H \is a fin_num by rewrite (ge0_fin_numE (measure_nonnegative md _)).
have cut := aer_flux_mask bh.
rewrite -(fineK fin) in cut.
exists (a* fine (D H)); split.
- by rewrite EFinM (fineK fin).
- exact (real_total_integral_scale hm a cut).
by apply: mulr_ge0 (ltW ap) _; have := measure_nonnegative md H; rewrite -(fineK fin) lee_fin.
Qed.
End FluxMasks.
