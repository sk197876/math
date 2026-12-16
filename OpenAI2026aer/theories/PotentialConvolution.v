(** OpenAI (2026), Lemma 2.4. The convolution of an integrable
    compact kernel and a positive finite measure. *)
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
From Federer Require Import TensorUP Hom FiniteCoordinates RealNormUP NormMetric
  HilbertFormCompactness NormDifferentialUP NormClassOneUP NormRegularity
  NormDifferentialDirectional NormPartialDerivative NormRegularityBilinear
  NormDifferentialScalarProduct NormRegularityOperations NormDifferentialSubtraction
  FiniteNormEquivalence SmoothCompactSet NormCompactScalarSummability
  EuclideanDistributionMeasureContext CompactScalarKernelDirectional
  CompactScalarDirectionalIntegralZero EllipticMixedDirectionals.
From Federer Require Import MeasureIntegralUniqueness StieltjesDistributionFunction
  BorelFunctionUP BorelFunctionBasic MeasureSplit.
From CalderonZygmund1952 Require Import CellIntegrals CompactPartial WeightedCancellation WeakMajorant
  NewtonianIntegral ConvolutionFubini.
From Federer Require Import RealTranslationIntegral.
From OpenAI2026aer Require Import PotentialMeasure PotentialFubini PotentialGradient ReflectedTest.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PotentialConvolution.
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
Local Notation hN := (inner_norm_real_norm hB).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m).
Local Notation smooth := (norm_class_all_orders hN hR (fun _ => True)).
Local Notation diff := (@has_norm_differential R V R^o N abs (fun _ => True)).
Local Notation field := (@is_norm_class_one_field R V R^o N abs (fun _ => True)).
Local Notation der := (@has_norm_partial_derivative R m R^o abs).
Local Notation cont f := (@norm_class_zero R V R^o N abs (fun _ => True) f).
Local Notation integral mu f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Local Notation L := (2 * (m%:R * omega)).
Local Notation meas := (aer_finite_measure R m).
Local Notation mu := (@aer_measure_value R m).
Local Notation mass := (@aer_mass R m).
Local Notation valm P := (aer_integral_value (mu P)).
Local Notation summ := (fun f : V -> R => forall P : meas, integral (mu P) f (valm P f)).
Variable P : meas.
Local Notation nu := (mu P).
Local Notation mn := (aer_measure_law P).
Local Notation ev := (valm P).
Variables (k : V -> R) (b s : R).
Local Notation H := (fun x : V => ev (fun y => `|k (x-y)|)).

(** Source for [aer_integral_constant]: blueprint
    eq:lt:new-potential-bounds. The input measure is finite. *)
Lemma aer_integral_constant c : integral nu (fun _ => c) (c * mass P).
Proof.
have eq : (fun _ : V => c) = (fun y => c * chi setT y).
  by apply: funext=> y; rewrite (characteristic_on_set (@CharacteristicFunction.laws R X _) I) mulr1.
rewrite eq; exact (cz_constant_integral mn _ (measure_measurable_whole mn) (aer_mass_value P)).
Qed.

Hypotheses (sk : smooth k) (ok : cz_supported s k).

(** Source for [aer_translate_absolute]: blueprint
    eq:lt:new-potential-bounds. Integrate the absolute value
    before applying Fubini's theorem. *)
Lemma aer_translate_absolute x :
  integral nu (fun y => `|k (x-y)|) (H x).
Proof.
have ck := norm_class_continuous (aer_reflection_smooth x sk 0%N).
have supp : cz_supported (N x+s) (fun y => `|k (x-y)|).
  by move=> y far; rewrite (@aer_reflection_support R m k x s ok y far) normr0.
exact (aer_measure_test P (cz_absolute_continuous ck) supp).
Qed.

(** Source for [aer_convolution_majorant]: blueprint
    eq:lt:new-potential-bounds. The convolution with the
    absolute value has mass equal to the product of masses. *)
Lemma aer_convolution_majorant :
  int (fun z => `|k z|) b -> int H (b * mass P).
Proof.
move=> bi.
apply: (@aer_positive_fubini R m P (fun x y => `|k (x-y)|) H (fun _ => b)).
- exact (continuous_borel_function
    (cz_difference_continuous (cz_absolute_continuous (norm_class_continuous (sk 0%N))))).
- by move=> x y; exact: normr_ge0.
- exact aer_translate_absolute.
- move=> y; exact (@real_translation_integral R V vol mv (-y) (fun z => `|k z|) b
    (@euclidean_distribution_measure_translation R m (-y)) bi).
exact (aer_integral_constant b).
Qed.

(** Source for [aer_convolution_weak]: blueprint
    eq:lt:new-potential-bounds. Apply Chebyshev's inequality to
    the nonnegative majorant on the whole space. *)
Theorem aer_convolution_weak (D t : R) :
  int (fun z => `|k z|) b -> b <= D -> 0 < t ->
  (vol [set x | (N x < 2)%R /\ (t < `|ev (fun y => k (x-y))|)%R] <=
    (D * mass P / t)%:E)%E.
Proof.
move=> bi bd tp.
have hi := aer_convolution_majorant bi.
have dom x : `|ev (fun y => k (x-y))| <= H x.
  exact (cz_integral_bound mn (aer_translate_summable x sk ok P)
    (aer_translate_absolute x) (fun _ => lexx _)).
have nn x := le_trans (normr_ge0 _) (dom x).
apply: (le_trans (y := (b * mass P / t)%:E)).
- apply: (cz_superlevel mv hi nn tp)=> x [_ high].
  exact (lt_le_trans high (dom x)).
by rewrite lee_fin ler_pM2r ?invr_gt0 //; exact (ler_wpM2r (aer_mass_nonnegative P) bd).
Qed.

End PotentialConvolution.
