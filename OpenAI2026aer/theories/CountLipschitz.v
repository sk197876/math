(** OpenAI (2026), Lemma 2.5. Extend the distribution bound
    to Lipschitz tests multiplied by the chart volume factor. *)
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
  LocalPotential CountGap CountSelection CountPropagation CountCriterion CountPotential CountBall CountTestError
  LipschitzAdjoint CountLimit TestApproximation TestAdjoint PotentialKernels.
From CalderonZygmund1952 Require Import KernelDilation GradientDilation GradientTrace
  GradientSquare.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CountLipschitz.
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
(** Source for [aer_count_lipschitz]: blueprint lt:scalar.
    Use a smaller radius than the distance of the support to
    the boundary of the doubled ball. The smoothing preserves
    the Lipschitz bound up to the factor a. *)
Theorem aer_count_lipschitz (p : V -> R) (s M c b : R) :
  (0 < m)%N -> aer_count_test_bound f c b ->
  s < 2 -> cont p -> cz_supported s p ->
  (forall z, `|p z| <= M) -> (forall x y, `|p x-p y| <= M*N (x-y)) ->
  `|valF p - c * valL p| <= b * M.
Proof.
move=> mp tests s2 cp op pb lip.
have [G [A [eta [a [Z kernel]]]]] := aer_potential_kernel_exists R mp.
have nf := aer_potential_field kernel.
have ap := cz_trace_mass nf.
apply: (@aer_count_limit R _ _ _ _ _ a (valL f) W ap)=> d dp.
have [r [rp near]] := aer_test_uniform cp op dp.
pose t := Num.min r (2-s).
have tp : 0 < t by rewrite /t lt_min rp subr_gt0.
pose h := Num.min 1 (t/2).
have hp : 0 < h by rewrite /h lt_min ltr01 divr_gt0 // ltr0n.
have h1 : h <= 1 by rewrite /h ge_min lexx.
have ht : h < t.
  rewrite /h gt_min; apply/orP; right.
  by rewrite ltr_pdivrMr ?ltr0n // -{1}(mulr1 t) ltr_pM2l // ltr1n.
rewrite /t lt_min in ht; move/andP: ht=> [hr hs].
have s' : h+s < 2 by rewrite -ltrBrDr.
have [sk ok kn ki] := cz_smoothing_density nf hp h1.
pose g := aer_adjoint (cz_kernel_dilate h eta) p.
have [u phi] := aer_adjoint_bounded_test sk ok kn ki cp op lip pb.
have cg := norm_class_continuous (aer_test_smooth phi 0%N).
have og := aer_test_supported phi.
have err := aer_adjoint_approximation cp op sk ok kn ki near hr.
exists (valF g), (valL g); split.
- exact (aer_count_uniform_error sf fn cp op cg og err).
- exact (aer_volume_uniform_error cp op cg og err s2 s').
exact (tests g u _ _ s' phi).
Qed.
End CountLipschitz.
