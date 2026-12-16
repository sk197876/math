(** OpenAI (2026), Lemma 2.5. Pass from Lebesgue measure
    and the count to the difference of the two masses. *)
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

Section CountPairing.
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
Hypotheses (dist : `|q%:R-c| * W <= 4*b) (ex : (vol (err q) <= (2*b)%:E)%E).

(** Source for [aer_count_pairing]: blueprint eq:lt:scalar-mass.
    The reference integral is v0 and the projected integral
    is z. Use the area formula only on the latter. *)
Lemma aer_count_pairing (a g : V -> R) (A v0 z w E : R) :
  0 <= A -> (forall x, U 1 x -> `|a x| <= A) ->
  (forall x, `|g x| <= 1) -> (forall x, ~ U 1 x -> g x = 0) ->
  int (fun x => g x * a x) v0 ->
  int (fun x => g x * a x * f x) w -> `|z-w| <= E ->
  `|z - q%:R * v0| <= E + A * ((6+4*q%:R)*b).
Proof.
move=> an ab gb go vi wi area.
pose h x := g x * a x.
have ho x : ~ U 1 x -> h x = 0 by move=> out; rewrite /h (go x out) mul0r.
have hb x : `|h x| <= A.
  case: (pselect (U 1 x))=> ux; last by rewrite (ho _ ux) normr0.
  rewrite /h normrM -{1}(mul1r A).
  exact (ler_pM (normr_ge0 _) (normr_ge0 _) (gb x) (ab x ux)).
have hi : int (fun x => h x * (f x - q%:R)) (w - q%:R * v0).
  have qi := @real_total_integral_scale R X vol mv _ _ q%:R vi.
  have eq : (fun x => h x * (f x - q%:R)) = (fun x => h x * f x - q%:R * h x).
    by apply: funext=> x; rewrite mulrBr [q%:R * _]mulrC.
  by rewrite eq; exact (real_total_integral_subtract mv wi qi).
have bd := aer_count_mass sf fn mp tests dist ex an hb ho hi.
have tri := ler_normD (z-w) (w - q%:R * v0).
rewrite addrA subrK in tri.
exact (le_trans tri (lerD area bd)).
Qed.
End CountPairing.
