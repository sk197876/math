(** OpenAI (2026), Lemma 2.4. The density of the absolutely
    continuous part with respect to Lebesgue measure. *)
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
From CalderonZygmund1952 Require Import CellIntegrals CompactPartial WeightedCancellation.
From Federer Require Import MeasureDerivationContext DerivationExistence DerivationIntegral
  MeasureDerivates AbsoluteContinuousPart MeasureAlmostBasic MeasureAlmostUP
  MeasureSubsetIntegral CoveringFiniteLimitBounds CoveringRelationLimits
  NoncenteredBallRelations EuclideanNoncenteredVitali PartialFunctionUP
  ExtendedRealOrderTopology PartialFunctionBasic.
From Federer Require Import MetricDiameterUP MetricDiameter CenteredBallRelations
  EuclideanApproximateContext.
From OpenAI2026aer Require Import PotentialMeasure PotentialSigned.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PotentialDensity.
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
Local Notation bn := (aer_measure_regular P).
Local Notation balls := (@centered_closed_ball_relation R X).
Local Notation D := (measure_derivate nu vol balls).
Local Notation good x b := (partial_function_graph D x b%:E).

(** Source for [aer_derivation_measure]: blueprint lt:potential
    and Federer 2.9.1, p. 152. Total finiteness implies
    finiteness on bounded sets. *)
Lemma aer_derivation_measure : is_derivation_measure nu.
Proof.
constructor; [exact mn|exact bn|move=> A _].
apply: (le_lt_trans (measure_mono mn (subsetT A))).
by rewrite (aer_mass_value P) ltry.
Qed.

(** Source for [aer_measure_density]: blueprint lt:potential.
    Take a real representative of the centred ball derivate. *)
Definition aer_measure_density (x : V) :=
  xget 0 [set b : R | good x b].

(** Source for [aer_measure_density_ae]: Federer 2.9.5, p. 154.
    The chosen real value agrees almost everywhere with the
    partial derivate and is then nonnegative. *)
Lemma aer_measure_density_ae :
  measure_almost_everywhere vol [set x |
    good x (aer_measure_density x) /\ (0 <= aer_measure_density x)%R].
Proof.
have ae := federer_2_9_5 (euclidean_approximate_context R m) aer_derivation_measure.
apply: (measure_almost_everywhere_mono mv _ ae)=> x [y [dy [yn yf]]].
have fin : y \is a fin_num by rewrite (ge0_fin_numE yn).
have ex : exists b : R, good x b by exists (fine y); rewrite fineK.
have gx : good x (aer_measure_density x) := @xgetPex _ 0 [set b : R | good x b] ex.
split=> //.
have eq := partial_function_single_valued dy gx.
by move: yn; rewrite eq lee_fin.
Qed.

(** Source for [aer_density_integral]: Federer 2.9.7, pp. 155–156.
    Identify the derivate with the Radon–Nikodym density of
    the absolutely continuous part. *)
Theorem aer_density_integral (A : set X) :
  measure_measurable vol A ->
  is_measure_subset_integral vol A D (measure_continuous_part nu vol A).
Proof.
move=> ma.
exact (federer_2_9_7 (euclidean_approximate_context R m) aer_derivation_measure ma).2.
Qed.

End PotentialDensity.

Section PotentialDensityDifference.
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
(** Source for [aer_signed_density]: blueprint lt:potential.
    Subtract the densities of the two positive measures. *)
Definition aer_signed_density (v : aer_signed_measure R m) (x : V) :=
  aer_measure_density v.1 x - aer_measure_density v.2 x.
End PotentialDensityDifference.
