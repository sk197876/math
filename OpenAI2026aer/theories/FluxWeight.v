(** OpenAI (2026), Lemma 6.2. Lift the integral from the weight to the bundle. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact
  TangentConeUP MeasureUP MeasureIntegralUP MeasurePushforward
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic MeasureSupport.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalVarifoldOpenRestriction.
From Federer Require Import BorelFunctionBasic.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral ReferenceWeight
  SelectionChart CompactCoordinates CoordinateGradient ContactFarBundle.
From Federer Require Import MeasureRestriction RadonCompactCoverCountablyMeasurable
  CountablyMeasurableUP BorelRegularMeasureUP RadonMeasureUP.
From Allard Require Import AllardLocalLimitStationary.
From Federer Require Import MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  RealPower CircularTrigonometryUP CircularTrigonometrySealed RealTrigonometryUP
  EuclideanLebesgueDimensions MeasureScaleIntegral StieltjesDistributionFunction SummableRealArithmetic
  BorelFamilyBasic RadonBorelRegularity.
From OpenAI2026aer Require Import BaseDilation SeparationDilation ContactPlacement
  ContactWeight ContactCell ContactFarChart ContactCombination ExcessProjection
  RealIntegrals WeightedImage GaussianKernel ContactBorelSource.
From Allard Require Import AllardLocalWeightRegularity AllardSplittingLocal.
From Federer Require Import MeasureSplit MeasureFiniteClosure
  CountablyMeasurableBasic CountablyMeasurableSubsets CountablyMeasurableUnions
  CountablyMeasurableBorelCore PartialFunctionUP PartialFunctionPrecomposition
  MeasurableFunctionUP PushforwardIntegral MeasureIntegralAlmostEquality.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxWeight.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation NT := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Variables (U : set X) (V : set (@metric_subset R GB (pt @^-1` U)) -> \bar R).
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation pos := (fun z : L => pt (set_val z)).
Local Notation weight := (@local_varifold_weight R n m U V).
Hypotheses (ou : open U) (var : allard_local_varifold V).

(** Source for [aer_flux_weight_countable]: blueprint pk:reverse.
    The weight need only be finite on compact subsets
    of the open set where the varifold is given. *)
Lemma aer_flux_weight_countable :
    measure_countably_measurable weight U.
Proof.
have [K [O [ck co _ cover]]] := open_set_compact_exhaustion ou.
have eqn : U = \bigcup_j K j.
  apply/seteqP; split=> x.
  - by move=> ux; have [j _ hit] := @cover _ ux; exists j=> //; exact ((co j).2 _ hit).
  by move=> [j _ hit]; exact ((ck j).2 _ hit).
rewrite [in X in measure_countably_measurable _ X]eqn.
apply: countably_measurable_countable_union; first exact: countableP.
move=> j; apply: finite_measurable_set_countably_measurable.
- exact (allard_local_weight_borel_measurable var
    (closed_borel_set (compact_closed (@metric_hausdorff R X) (ck j).1))).
exact (allard_local_weight_finite var (ck j).1 (ck j).2).
Qed.

(** Source for [aer_flux_weight_preimage]: blueprint eq:pk:flux-moments.
    Take a Borel core in U. The inverse image of the
    remainder is null by the definition of the weight. *)
Lemma aer_flux_weight_preimage (B : set X) :
    measure_measurable weight B -> measure_measurable V (pos @^-1` B).
Proof.
move=> mb.
have mw := allard_local_weight_is_measure var.
have br := allard_local_weight_borel_regular ou var.
have cut := measure_measurable_intersection mw mb
  (allard_local_weight_borel_measurable var (open_borel_set ou)).
have cnt := measurable_subset_countably_measurable mw cut (@subIsetr X B U)
  aer_flux_weight_countable.
have [D [bd [sub null]]] := countably_measurable_borel_core mw br cnt.
pose N0 := ((B `&` U) `\` D)%classic.
have eqn : pos @^-1` B = (pos @^-1` D) `|` (pos @^-1` N0).
  apply/seteqP; split=> z.
  - move=> bz; case: (pselect (D (pos z)))=> hit; first by left.
    by right; split=> //; split=> //; exact (set_valP z).
  move=> [hit | rest]; first exact (sub _ hit).1.
  exact rest.1.1.
rewrite eqn; apply: (@measure_measurable_union R L V var.1 _ _).
- apply: (borel_regular_borel_measurable var.1 (radon_borel_regular var.1 var.2)).
  exact (borel_function_preimage (continuous_borel_function
    (@aer_position_continuous R n m U)) bd).
exact (measure_null_measurable var.1 null).
Qed.

(** Source for [aer_flux_weight_pullback]: blueprint eq:pk:flux-moments.
    Integrate the higher moment on the same bundle as
    the mixed flux. *)
Theorem aer_flux_weight_pullback (f : X -> R) (a : R) :
    is_measure_integral weight (real_total_integrand f) a%:E ->
    is_measure_integral V (real_total_integrand (fun z => f (pos z))) a%:E.
Proof.
move=> value.
have meas : is_measure_measurable_function V
    (partial_function_precompose pos (real_total_integrand f)).
  constructor.
  - rewrite partial_function_precompose_domain.
    exact (measurable_function_domain value.1).
  move=> B ob; rewrite partial_function_precompose_preimage.
  exact (aer_flux_weight_preimage (measurable_function_open_preimage value.1 ob)).
have iv := (@measure_pushforward_integral_iff R L X V var.1 pos _ meas a%:E).2 value.
exact iv.
Qed.
End FluxWeight.
