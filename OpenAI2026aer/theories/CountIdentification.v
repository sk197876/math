(** OpenAI (2026), Lemma 2.5. Determine the integer by a
    normalised test of the projected mass in chart coordinates. *)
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
From Federer Require Import CubicalRetraction.
From OpenAI2026aer Require Import PotentialMeasure PotentialSigned PotentialDensity CountMeasure
  PotentialWeakSum CountAction PotentialGradient PotentialProfile TestConstant
  LocalPotential CountGap CountSelection CountPropagation CountCriterion CountPotential CountBall CountTestError
  CountLipschitz CountCutoff CountCutoffTest CountMajorant CountMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CountIdentification.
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
Local Notation v := (aer_count_action sf fn).
Local Notation U b := [set x : X | N x < b].
Local Notation weak := (@aer_weak_estimate R m).
Local Notation err q := (U 2 `&` [set x | f x <> q%:R]).
Local Notation bad c t := (U 2 `&` [set x | t < `|f x-c|]).
Local Notation W := (omega * (2:R)^+m).
Local Notation natural := (measure_almost_everywhere vol
  [set x | U 2 x -> exists j : nat, f x = j%:R]).
Local Notation valF p := (valL (fun x => p x * f x)).
Variables (c b : R) (q : nat).
Hypotheses (mp : (0 < m)%N) (tests : aer_count_test_bound f c b).

(** Source for [aer_count_mass_test]: blueprint lt:scalar.
    Here p is the product of the test with the volume factor
    and z is the integral of the test against projected mass.
    The area comparison contributes the error E. *)
Lemma aer_count_mass_test (p : V -> R) (s M z E : R) (Q : nat) :
  `|q%:R-c| <= 1/8 -> s < 2 -> cont p -> cz_supported s p ->
  (forall x, `|p x| <= M) -> (forall x y, `|p x-p y| <= M*N (x-y)) ->
  int p 1 -> `|z - valF p| <= E -> E + b*M <= 1/4 -> `|z-Q%:R| <= 1/4 ->
  q = Q.
Proof.
move=> qc s2 cp op pb lip unit area small hit.
have one := aer_count_lipschitz sf fn mp tests s2 cp op pb lip.
rewrite (aer_integral_value_eq unit) mulr1 in one.
have tri := ler_normD (z-valF p) (valF p-c).
rewrite addrA subrK in tri.
exact (aer_count_by_average qc (le_trans tri (le_trans (lerD area one) small)) hit).
Qed.
End CountIdentification.
