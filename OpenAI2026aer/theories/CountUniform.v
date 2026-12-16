(** OpenAI (2026), Lemma 2.5. Uniform constants in the
    two estimates for the count on the intermediate ball. *)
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
  CountLipschitz CountCutoff CountCutoffTest CountMajorant CountMass CountThreshold.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CountUniform.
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
Local Notation U b := [set x : X | N x < b].
Local Notation weak := (@aer_weak_estimate R m).
Local Notation W := (omega * (2:R)^+m).

(** Source for [aer_count_uniform]: blueprint lt:potential,
    eq:lt:count-exception and eq:lt:distribution-control.
    Choose the constant before the count. The cost of the
    gradient equation is bounded by G times the energy. *)
Theorem aer_count_uniform (G : R) :
  (0 < m)%N -> 0 <= G ->
  exists B : R, 0 <= B /\
    forall (f : V -> R) (sf : sm f) (fn : forall x, 0 <= f x)
      (F : 'I_m -> 'I_m -> signed) (g : 'I_m -> signed) (eps : R),
      aer_gradient_equation (aer_count_action sf fn) F g ->
      aer_gradient_cost F g <= G*eps ->
      exists c : R, weak (fun x => f x-c) (B*eps) /\ aer_count_test_bound f c (B*eps).
Proof.
move=> mp gn.
have [D [dp estimate]] := aer_lemma_2_4 R mp.
exists (D*G); split; first exact (mulr_ge0 (ltW dp) gn).
move=> f sf fn F g eps eq small.
have [c [weak0 control]] := estimate (aer_count_action sf fn) F g _ eq small.
exists c; rewrite -mulrA; split; first exact (aer_count_action_weak weak0).
move=> p u s M s2 phi.
have pi := aer_count_action_integral sf fn (norm_class_continuous (aer_test_smooth phi 0%N))
  (aer_test_supported phi).
by rewrite (aer_integral_value_eq pi); exact (control p u s M s2 phi).
Qed.

(** Source for [aer_count_unique]: blueprint lt:scalar.
    A second integer with the same bound on its exceptional
    volume must agree with the first. *)
Lemma aer_count_unique (mu : set X -> \bar R) (f : V -> R) (w d : R) (q r : nat) :
  is_measure mu -> mu (U 2) = w%:E -> 0 < w -> d < 1/2 ->
  (mu (U (2:R)%R `&` [set x | f x <> q%:R]) <= (d*w)%:E)%E ->
  (mu (U (2:R)%R `&` [set x | f x <> r%:R]) <= (d*w)%:E)%E -> q = r.
Proof.
move=> mm vol2 wp small eq er.
apply: (aer_count_overlap mm); apply: (le_lt_trans (leeD eq er)).
rewrite setIid vol2 -EFinD lte_fin -mulrDl -{2}(mul1r w) ltr_pM2r //.
by lra.
Qed.
End CountUniform.
