(** OpenAI (2026), Lemma 2.5. Pass uniform errors through
    the two integrals of the distribution estimate. *)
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
  LocalPotential CountGap CountSelection CountPropagation CountCriterion CountPotential CountBall.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CountTestError.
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
Variables (p g : V -> R) (s r t a : R).
Hypotheses (cp : cont p) (op : cz_supported s p)
  (cg : cont g) (og : cz_supported r g) (tn : 0 <= t)
  (err0 : forall x, `|g x - a * p x| <= t).

(** Source for [aer_count_integral_value]: blueprint lt:scalar.
    A continuous function with compact support can be paired
    with the summable count. *)
Lemma aer_count_integral_value : int (fun x => p x * f x) (valF p).
Proof.
have pi := aer_count_action_integral sf fn cp op.
by rewrite (aer_integral_value_eq pi).
Qed.

(** Source for [aer_count_uniform_error]: blueprint lt:scalar.
    Use the total count as a majorant for the error. *)
Lemma aer_count_uniform_error :
  `|valF g - a * valF p| <= t * valL f.
Proof.
have [b fi] := sf.
have gi := aer_count_action_integral sf fn cg og.
rewrite (aer_integral_value_eq fi) (aer_integral_value_eq gi).
have pi := @real_total_integral_scale R X vol mv _ _ a aer_count_integral_value.
have ci := @real_total_integral_scale R X vol mv _ _ t fi.
apply: (cz_integral_bound mv (real_total_integral_subtract mv gi pi) ci)=> x.
by rewrite mulrA -mulrBl normrM (ger0_norm (fn _)); exact (ler_wpM2r (fn _) (err0 x)).
Qed.

(** Source for [aer_volume_uniform_error]: blueprint lt:scalar.
    The two tests vanish outside the doubled ball. *)
Lemma aer_volume_uniform_error :
  s < 2 -> r < 2 -> `|valL g - a * valL p| <= t * W.
Proof.
move=> s2 r2.
have [b pi] := cz_compact_integral cp op.
have [d gi] := cz_compact_integral cg og.
rewrite (aer_integral_value_eq pi) (aer_integral_value_eq gi).
have ai := @real_total_integral_scale R X vol mv _ _ a pi.
have meas2 := borel_regular_borel_measurable mv (euclidean_lebesgue_borel_regular R m)
  (closed_borel_set (@metric_closed_ball_closed R X 0 2)).
have mi := cz_constant_integral mv t meas2 (euclidean_closed_ball_normalized_volume 0 (ler0n R 2)).
apply: (cz_integral_bound mv (real_total_integral_subtract mv gi ai) mi)=> x.
case: (pselect (B 0 2 x))=> bx.
- by rewrite (characteristic_on_set (@CharacteristicFunction.laws R X _) bx) mulr1; exact (err0 x).
have far : 2 < N x.
  rewrite ltNge; apply/negP=> nx; apply: bx.
  by rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE subr0.
by rewrite (characteristic_off_set (@CharacteristicFunction.laws R X _) bx)
  (og (lt_trans r2 far)) (op (lt_trans s2 far)) !mulr0 subrr normr0.
Qed.
End CountTestError.
