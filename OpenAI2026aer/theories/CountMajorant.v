(** OpenAI (2026), Lemma 2.5. Bound the total count error
    by a signed integral and the exceptional volume. *)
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
  CountLipschitz CountCutoff CountCutoffTest.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CountMajorant.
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
Variable Z : set X.
Hypothesis cover : err q `<=` Z.

(** Source for [aer_count_negative]: blueprint eq:lt:scalar-mass.
    A deficit in the count is at most the selected integer
    and can occur only on the exceptional set in the doubled ball. *)
Lemma aer_count_negative x : 0 <= majorant Z x.
Proof.
have [lo hi] := andP (aer_count_cutoff_bounds x).
case: (pselect (Z x))=> zx.
- rewrite (characteristic_on_set (laws _) zx) mulr1.
  have one := mulr_ge0 lo (fn x).
  have two := ler_wpM2r (ler0n R q) hi.
  rewrite mulrBr; move: (ler0n R q); lra.
rewrite (characteristic_off_set (laws _) zx) mulr0 addr0.
case: (ltP (N x) 2)=> near.
- have same : f x = q%:R by apply: contrapT=> ne; apply: zx; apply: cover; split.
  by rewrite same subrr mulr0.
have far : 3/2 < N x by lra.
by rewrite (aer_count_cutoff_off far) mul0r.
Qed.

(** Source for [aer_count_absolute]: blueprint eq:lt:scalar-mass.
    On the inner ball the integrand of the signed test equals
    the count minus q. Add twice the bound for its negative part. *)
Lemma aer_count_absolute x :
  N x < 1 -> `|diff0 x| <= majorant Z x.
Proof.
move=> inside; rewrite (aer_count_cutoff_inner (ltW inside)) mul1r.
case: (pselect (Z x))=> zx.
- rewrite (characteristic_on_set (laws _) zx) mulr1 ler_norml.
  move: (ler0n R q) (fn x)=> hn fx; by apply/andP; split; lra.
have same : f x = q%:R.
  apply: contrapT=> ne; apply: zx; apply: cover; split=> //=.
  by apply: (lt_trans inside); rewrite ltr1n.
by rewrite same subrr normr0 (characteristic_off_set (laws _) zx) mulr0 addr0.
Qed.

(** Source for [aer_count_majorant]: blueprint eq:lt:scalar-mass.
    Allow any bounded test supported in the inner ball. *)
Lemma aer_count_majorant (g : V -> R) (A : R) :
  0 <= A -> (forall x, `|g x| <= A) -> (forall x, ~ U 1 x -> g x = 0) ->
  forall x, `|g x * diff0 x| <= A * majorant Z x.
Proof.
move=> an gb go x.
case: (pselect (U 1 x))=> ux.
- rewrite normrM; exact (ler_pM (normr_ge0 _) (normr_ge0 _) (gb x) (aer_count_absolute ux)).
rewrite (go _ ux) mul0r normr0.
exact (mulr_ge0 an (aer_count_negative x)).
Qed.
End CountMajorant.
