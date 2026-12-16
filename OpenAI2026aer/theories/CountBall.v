(** OpenAI (2026), Lemma 2.5. Pass from Lebesgue measure to
    reference volume for the exceptional count. *)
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
  PotentialWeakSum CountAction PotentialGradient PotentialProfile TestConstant
  LocalPotential CountGap CountSelection CountPropagation CountCriterion CountPotential.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CountBall.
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
(** Source for [aer_intermediate_volume]: blueprint lt:scalar
    and Federer 2.7.16, p. 135. *)
Lemma aer_intermediate_volume : vol (U 2) = W%:E.
Proof.
have eq : U 2 = [set x : X | N (x-0) < 2] by apply: funext=> x; rewrite /= subr0.
by rewrite eq; exact (@euclidean_ball_measure R m 0 2 (ltr0n R 2)).
Qed.

(** Source for [aer_intermediate_count]: blueprint eq:lt:count-exception.
    Keep the estimate for Lebesgue measure for use with tests.
    The volume factor of the chart converts the same estimate
    to one for the reference measure. *)
Lemma aer_intermediate_count (c b : R) (nu : set X -> \bar R) (A : R) :
  natural -> weak (fun x => f x-c) b -> 0 <= b -> 16*b < W ->
  (forall (Z : set X) (p : R), Z `<=` U 2 ->
    (vol Z <= p%:E)%E -> (nu Z <= (A * p)%:E)%E) ->
  exists q : nat,
    [ /\ `|q%:R-c| <= 1/8, `|q%:R-c| * W <= 4*b,
      (vol (err q) <= (2*b)%:E)%E & (nu (err q) <= (A*(2*b))%:E)%E ].
Proof.
move=> ints est bn small wtbd.
have [q [qc dist ex]] := @aer_count_selection R X vol mv (U 2) f W b c
  aer_intermediate_volume bn small ints est.
exists q; split=> //.
exact (wtbd (err q) _ (fun x hx => proj1 hx) ex).
Qed.

(** Source for [aer_intermediate_majority]: blueprint lt:scalar.
    A majority in reference volume identifies the count selected
    in Euclidean coordinates. *)
Lemma aer_intermediate_majority (q Q : nat) (nu : set X -> \bar R) (w d : R) :
  is_measure nu -> 0 < w -> d < 1/2 ->
  (nu (err q) <= (d*w)%:E)%E ->
  ((w/2)%:E < nu (U (2:R)%R `&` [set x | f x = Q%:R]))%E ->
  q = Q.
Proof.
move=> mn wp dh ex maj.
apply: (aer_count_majority mn); apply: (le_lt_trans ex); apply: (lt_trans _ maj).
by rewrite lte_fin mulrC -{2}(mulr1 w) -mulrA ltr_pM2l.
Qed.
End CountBall.
