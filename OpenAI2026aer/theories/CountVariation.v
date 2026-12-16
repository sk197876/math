(** OpenAI (2026), Lemma 2.5. The inner mass estimate for
    the Radon variation and the volume of exceptional fibres. *)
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
  CountLipschitz CountCutoff CountCutoffTest CountMajorant CountMass CountPairing CountIdentification.
From Federer Require Import MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  SummableRealFunctionUP FiniteSignedRealIntegral MeasureIntegralUniqueness
  RealIntegralFunctionalUP RealIntegralFunctional RadonCompactScalarIntegral
  FunctionLatticeUP CompactSupportFunctionUP CompactSupportFunctionLattice
  VectorFunctionLattice CompactUniformNorm DaniellIntegralUP DaniellVariationUP
  DaniellVariation DaniellVariationFunctionals CompactDaniellTotalVariation
  CompactSupportRadonRepresentation VectorVariationSupremum ExtendedRealBoundsUP
  CompactOpenContentUP RadonPositiveCompactOpenContent RadonPositiveCompactUniqueness.
From OpenAI2026aer Require Import TotalVariation VariationOpen MassVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CountVariation.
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
Local Notation mval := (@aer_measure_value R m).
Local Notation mass := (@aer_mass R m).
Local Notation valm P := (aer_integral_value (mval P)).
Local Notation summ := (fun f : V -> R => forall P : meas, integral (mval P) f (valm P f)).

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
Variables (nu mu : set X -> \bar R).
Hypotheses (mn : is_measure nu) (rn : is_radon_measure nu)
  (mm : is_measure mu) (rm : is_radon_measure mu).
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation proj := (radon_compact_integral mn rn).
Local Notation ref := (radon_compact_integral mm rm).
Local Notation M := (aer_mass_action mn rn mm rm).
Variable a : V -> R.

(** Source for [aer_count_comparison]: blueprint lt:jacobian,
    item:lt:jac:compare, in coordinates on the inner ball.
    The second integral uses the count with its multiplicity. *)
Definition aer_count_comparison (E : R) :=
  forall g, K g -> real_function_support g `<=` U 1 -> (forall x, `|g x| <= 1) ->
    int (fun x => g x * a x) (ref g) /\
    exists w : R, int (fun x => g x * a x * f x) w /\ `|proj g - w| <= E.

Variables (c b A E : R) (q : nat).
Hypotheses (mp : (0 < m)%N) (tests : aer_count_test_bound f c b)
  (dist : `|q%:R-c| * W <= 4*b) (ex : (vol (err q) <= (2*b)%:E)%E)
  (an : 0 <= A) (ab : forall x, U 1 x -> `|a x| <= A)
  (area : aer_count_comparison E).

(** Source for [aer_count_variation]: blueprint eq:lt:scalar-mass,
    first summand. Take the supremum of the bounds on pairings. *)
Lemma aer_count_variation (rho : set X -> \bar R) :
  aer_total_variation (M q%:R) rho ->
  (rho (U (1:R)%R) <= (E + A * ((6+4*q%:R)*b))%:E)%E.
Proof.
move=> tv.
have ou : open (U (1:R)%R).
  have eq : U (1:R)%R = [set x : X | mdist (0 : X) x < 1].
    by apply: funext=> x; rewrite /= metric_sym inner_metric_distanceE subr0.
  by rewrite eq; exact: metric_open_ball_open.
apply: (aer_total_variation_open tv ou)=> g kg gb sg.
have [vi [w [wi cmp]]] := @area g kg sg gb.
have go x : ~ U 1 x -> g x = 0.
  move=> out; apply: real_function_zero_off_support=> gx; exact (out (sg x gx)).
exact (aer_count_pairing sf fn mp tests dist ex an ab gb go vi wi cmp).
Qed.

(** Source for [aer_count_variation_sum]: blueprint eq:lt:scalar-mass.
    The exceptional volume estimate on the doubled ball
    controls the corresponding volume on the inner ball. *)
Theorem aer_count_variation_sum (rho : set X -> \bar R) :
  aer_total_variation (M q%:R) rho -> (mu (err q) <= (A*(2*b))%:E)%E ->
  (rho (U (1:R)%R) + mu (U (1:R)%R `&` [set x | f x <> q%:R]) <=
    (E + A * ((8+4*q%:R)*b))%:E)%E.
Proof.
move=> tv badq.
have sub : U (1:R)%R `&` [set x | f x <> q%:R] `<=` err q.
  move=> x [inside ne]; split=> //=.
  by apply: (lt_trans inside); rewrite ltr1n.
have bd := leeD (aer_count_variation tv) (le_trans (measure_mono mm sub) badq).
rewrite -EFinD in bd.
apply: (le_trans bd); rewrite lee_fin.
by rewrite (_ : E+A*((6+4*q%:R)*b)+A*(2*b) = E+A*((8+4*q%:R)*b)) //; ring.
Qed.
End CountVariation.
