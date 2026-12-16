(** Calderón–Zygmund (1952), Chapter I. Integration of the
    convolution of two nonnegative functions. *)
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
  EllipticProductMeasurability BorelFunctionUP BorelFunctionBasic.

From Federer Require Import RealNormUP NormMetric HilbertFormCompactness
  NormClassOneUP NormRegularity EuclideanDistributionMeasureContext.
From Federer Require Import NormMetricSubtractContinuity NormClassZeroTopology
  ScalarNormExtendedEmbedding TopologicalProductMaps BorelFiniteRealProduct
  RealTranslationIntegral EuclideanReflectionTranslation InjectivePushforwardIntegral
  PartialFunctionPrecomposition.
From CalderonZygmund1952 Require Import PositiveFubini.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConvolutionFubini.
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
Local Notation line := (real_line_metric R).
Local Notation borel f := (@is_borel_function X [the topologicalType of line] f).
Local Notation prod := [the topologicalType of (X*X)%type].
Local Notation mul_int := (product_measure mv mv).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation NT := (real_norm_metric_space hN).
Local Notation RT := (real_norm_metric_space hR).
Local Notation cont f := (@norm_class_zero R V R^o N abs (fun _ => True) f).
Variables (k u g : V -> R) (a b : R).

(** Source for [cz_difference_continuous]: blueprint eq:weak:L2.
    Joint continuity of a translated kernel. *)
Lemma cz_difference_continuous :
  cont k -> continuous (fun p : prod => (k (p.1-p.2) : line)).
Proof.
move=> ck.
have incl := @euclidean_distribution_inner_to_norm R m.
have pair := continuous_product_maps incl incl.
have sub := @real_norm_metric_subtract_continuous R V N hN.
have kc : continuous (fun x : NT => (k x : RT)).
  move=> x; exact (@norm_class_zero_continuous_at R V R^o N abs hN hR _ _ x ck I).
move=> p; exact (continuous_comp (continuous_comp (continuous_comp (pair p)
  (sub (p.1,p.2))) (kc (p.1-p.2))) (@scalar_norm_real_identity_continuous R _)).
Qed.

(** Source for [cz_reflected_integral]: blueprint eq:weak:L2.
    Translation followed by reflection preserves Lebesgue measure. *)
Lemma cz_reflected_integral : int k a ->
  forall x : V, int (fun y => k (x-y)) a.
Proof.
move=> ki x.
have inj : injective (fun y : V => x-y) by move=> y z /addrI /oppr_inj.
have back := (@injective_pushforward_integral_iff R X X vol mv (fun y => x-y)
  (real_total_integrand k) inj a%:E).2.
rewrite (@euclidean_reflection_translation_measure R m x) in back.
apply: (measure_integral_graph_equivalent _ (back ki))=> y z.
change (partial_function_graph (real_total_integrand k) (x-y) z <->
  partial_function_graph (real_total_integrand (fun t => k (x-t))) y z).
by rewrite !real_total_integrand_graph.
Qed.

(** Source for [cz_convolution_mass]: blueprint eq:weak:L2.
    Integrate first with respect to the centre and then use
    translation invariance. *)
Theorem cz_convolution_mass :
  cont k -> borel u -> (forall x, 0 <= k x) -> (forall x, 0 <= u x) ->
  int k a -> int u b ->
  (forall x : V, int (fun y => k (x-y)*u y) (g x)) -> int g (a*b).
Proof.
move=> ck bu kn un ki ui gi.
apply: (@cz_positive_fubini R m (fun x y => k (x-y)*u y) g (fun y => a*u y) (a*b)).
- apply: borel_finite_real_product; first exact (continuous_borel_function (cz_difference_continuous ck)).
  exact (borel_function_composition (continuous_borel_function (@second_projection_continuous X X)) bu).
- by move=> x y; exact (mulr_ge0 (kn _) (un _)).
- exact gi.
- move=> y; have trans := @real_translation_integral R V vol mv (-y) k a
    (@euclidean_distribution_measure_translation R m (-y)) ki.
  have eq : (fun x => k (x-y)*u y) = (fun x => u y*k (x-y)) by apply: funext=> x; rewrite mulrC.
  rewrite eq [a*_]mulrC; exact (@real_total_integral_scale R X vol mv _ _ (u y) trans).
exact (@real_total_integral_scale R X vol mv _ _ a ui).
Qed.

End ConvolutionFubini.
