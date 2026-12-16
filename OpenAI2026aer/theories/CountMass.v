(** OpenAI (2026), Lemma 2.5. Integrate the count error
    on the unit ball with the physical volume factor. *)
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
  CountLipschitz CountCutoff CountCutoffTest CountMajorant.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CountMass.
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
Local Notation p := (@aer_count_cutoff R m).
Variables (c b : R) (q : nat).
Hypotheses (mp : (0 < m)%N) (tests : aer_count_test_bound f c b)
  (dist : `|q%:R-c| * W <= 4*b).
Local Notation laws := (@CharacteristicFunction.laws R X).
Local Notation diff0 x := (f x - q%:R).
Local Notation majorant Z x := (p x * diff0 x + 2*q%:R * chi Z x%R).
Hypothesis ex : (vol (err q) <= (2*b)%:E)%E.

(** Source for [aer_count_majorant_integral]: blueprint eq:lt:scalar-mass.
    A measurable hull preserves the outer volume. Thus no
    measurability of the chosen exceptional set is needed. *)
Lemma aer_count_majorant_integral :
  exists (Z : set X) (d : R), [ /\ err q `<=` Z,
    int (fun x => majorant Z x) d & d <= (6+4*q%:R)*b ].
Proof.
have reg := borel_regular_is_regular mv (euclidean_lebesgue_borel_regular R m).
have [Z [cover [mz ze]]] := reg (err q).
have finite : vol Z \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative mv _)).
  by rewrite -ze; exact (le_lt_trans ex (ltry _)).
have zv := esym (fineK finite).
have le : fine (vol Z) <= 2*b by rewrite -lee_fin -zv -ze.
have ci := cz_constant_integral mv (2*q%:R) mz zv.
have di := real_total_integral_add mv (aer_cutoff_count_integral sf fn q) ci.
have one := le_trans (ler_norm _) (aer_cutoff_count_error sf fn mp tests dist).
have two := ler_wpM2l (mulr_ge0 (ler0n R 2) (ler0n R q)) le.
exists Z; eexists; split; first exact cover.
- exact di.
apply: (le_trans (lerD one two)).
by rewrite (_ : 6*b + 2*q%:R*(2*b) = (6+4*q%:R)*b) //; ring.
Qed.

(** Source for [aer_count_mass]: blueprint eq:lt:scalar-mass.
    The estimate holds for every integrable pairing with a
    bounded test vanishing outside the unit ball. *)
Theorem aer_count_mass (g : V -> R) (A u : R) :
  0 <= A -> (forall x, `|g x| <= A) -> (forall x, ~ U 1 x -> g x = 0) ->
  int (fun x => g x * diff0 x) u ->
  `|u| <= A * ((6+4*q%:R)*b).
Proof.
move=> an gb go ui.
have [Z [d [cover di bd]]] := aer_count_majorant_integral.
have ai := @real_total_integral_scale R X vol mv _ _ A di.
exact (le_trans (cz_integral_bound mv ui ai (aer_count_majorant fn cover an gb go))
  (ler_wpM2l an bd)).
Qed.
End CountMass.
