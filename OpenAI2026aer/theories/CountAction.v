(** OpenAI (2026), Lemma 2.5. Apply the scalar potential
    estimate to the count times Lebesgue measure. *)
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
From Federer Require Import MeasureDensity RealFiniteDensityIntegral
  PartialExtendedOrderLoci RealTotalCharacteristicBounds DensityBorelRegular
  SummableDensityMass NonnegativeDensityOriginalDerivate MeasurableFunctionUP
  MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic.
From Federer Require Import RealSubsetIntegralGraph LatticeL1ApproximationLaws.
From OpenAI2026aer Require Import PotentialMeasure PotentialSigned PotentialDensity CountMeasure
  PotentialWeakSum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CountAction.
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

Local Notation valL := (@aer_integral_value R m vol).
Local Notation signed := (aer_signed_measure R m).
Local Notation act := (@aer_act R m).
Local Notation sizev := (@aer_signed_mass R m).
Local Notation wt f := (measure_with_density vol (real_total_integrand f)).
Local Notation sm f := (summable_real_functions vol f).
Variable f : V -> R.
Hypotheses (sf : sm f) (fn : forall x, 0 <= f x).
Local Notation zero := (fun _ : V => (0:R)).
Local Notation sz := (ex_intro (fun a => int zero a) 0 (real_total_zero_integral mv)).
Local Notation nz := (fun _ : V => lexx (0:R)).
Local Notation weak := (@aer_weak_estimate R m).

(** Source for [aer_count_action]: blueprint lt:scalar.
    Use zero for the negative measure. *)
Definition aer_count_action : signed :=
  (aer_count_measure sf fn, aer_count_measure sz nz).

(** Source for [aer_count_action_density]: blueprint eq:lt:count-exception.
    The second density vanishes almost everywhere. *)
Lemma aer_count_action_density :
  measure_almost_everywhere vol [set x | aer_signed_density aer_count_action x = f x].
Proof.
have both := measure_almost_everywhere_and mv (aer_count_measure_density sf fn)
  (aer_count_measure_density sz nz).
apply: (measure_almost_everywhere_mono mv _ both)=> x [fx zx].
by rewrite /= /aer_signed_density /aer_count_action /= fx zx subr0.
Qed.

(** Source for [aer_count_action_integral]: blueprint lt:scalar.
    Pairing a compactly supported test with the count. *)
Lemma aer_count_action_integral (g : V -> R) (s : R) :
  cont g -> cz_supported s g ->
  int (fun x => g x * f x) (act aer_count_action g).
Proof.
move=> cg og.
have zi := aer_count_measure_test sz nz cg og.
have vz : valm (aer_count_measure sz nz) g = 0.
  have eq : (fun x => g x * 0) = zero by apply: funext=> x; rewrite mulr0.
  rewrite eq in zi.
  by have vi := measure_integral_unique zi (real_total_zero_integral mv); injection vi.
rewrite /aer_act /aer_count_action /= vz subr0.
exact (aer_count_measure_test sf fn cg og).
Qed.

(** Source for [aer_count_action_weak]: blueprint eq:lt:count-exception.
    No extra term in the estimate arises from the choice of
    the representative of the count. *)
Lemma aer_count_action_weak (c D : R) :
  weak (fun x => aer_signed_density aer_count_action x - c) D ->
  weak (fun x => f x-c) D.
Proof.
move=> bound t tp.
pose P := [set x | aer_signed_density aer_count_action x = f x].
pose E := [set x : X | N x < 2 /\ t < `|aer_signed_density aer_count_action x-c|].
pose A := [set x : X | N x < 2 /\ t < `|f x-c|].
have cover : A `<=` (~` P) `|` E.
  move=> x [inside gt]; case: (pselect (P x))=> px; last by left.
  by right; split=> //; rewrite px.
have bd := @measure_binary_cover R X vol mv _ _ _ cover.
rewrite aer_count_action_density add0e in bd.
exact (le_trans bd (bound t tp)).
Qed.
End CountAction.
