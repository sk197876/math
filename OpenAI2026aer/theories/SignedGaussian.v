(** OpenAI (2026), Lemma 5.3. Application of Proposition 4.3 to a Gaussian. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground InnerNorm InnerMetric InnerNormedTopology
  GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  EuclideanLebesgueHaar FiniteCoordinates RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP MetricClosedBalls.
From Federer Require Import NonnegativeSum NonnegativeSumScale NonnegativeSumAdd
  NonnegativeSumSupport.
From OpenAI2026aer Require Import GaussianKernel ContactCell ContactGaussian
  ContactHeatKernel ContactScalar.
From Federer Require Import MeasureUP MeasureBasic MeasureIntegralUP
  MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  MeasureRestriction TopologicalBorel RealTotalCharacteristicBounds.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import ContactTransfer ContactBorelSource ContactMeasure
  LocalisationBackground LocalisationConclusion ContactVisits ContactRoom
  ContactWeight ContactNodeRoom ContactParameters ContactDomain ContactBorel
  TotalVariation.
From Federer Require Import CompactMetricSubset TopologicalProductMaps
  MeasurePushforward RadonMeasureUP MeasureSupport DaniellIntegralUP
  CompactSupportFunctionUP RadonBorelRegularity BorelRegularMeasureUP
  CompactFiniteMeasurePushforward StructureEuclideanFiniteRadon.
From OpenAI2026aer Require Import ContactNodeMass ContactUniform
  ContactThreshold MassVariation ContactChart ContactCombination
  ContactMassOrder ContactPlacement ContactPlacementTests ContactChartComponents
  GaussianProbes GaussianCutoff ContactDomination ExcessTranslation
  NearHitMeasure ContactProbability.
From Federer Require Import MonotoneDaniellIntegralUP.
From Federer Require Import RealNormUP Hom FunctionLatticeUP.
From Federer Require Import NormMetricScaleContinuity.
From Federer Require Import EuclideanLebesgueDimensions EuclideanBallVolume
  MeasureScaleIntegral.

From OpenAI2026aer Require Import InwardSignedWeight NearHitRates ExcessUnitTests.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.


Section SignedGaussian.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation Y := (metric_product V [the metricType R of line]).
Local Notation G := (@aer_contact_gaussian R n).
Local Notation S := (@aer_contact_cube R n).
Local Notation Z l := [the metricType R of (@metric_subset R V (S l))].
Local Notation j l := (fun z : Z l => (val z : X)).
Local Notation E := (@RealExponential.exponential R).
Local Notation pow := (@real_power R).
Local Notation centre := (@aer_contact_midpoint R n).
Local Notation background l d :=
  (@aer_localisation_background R n l d (Z l) (j l)).
Let l := (16*1 : R).
Local Notation z0 := (centre l).
Local Notation J := (j l).
Local Notation measure := (set X -> \bar R).
Local Notation d := (@aer_contact_displacement R n 0 1).
Local Notation ball := (@metric_closed_ball R V).
Local Notation patch := (ball 0 (4*1)%R).
Local Notation pos := (@positive_function_lattice R X
  (@compactly_supported_continuous_functions R X)).
Local Notation value := (@radon_value R V).
Local Notation term := (@radon_value R (Z l)).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation act := (@aer_contact_combination R V).
Local Notation tau := (@aer_contact_total R V).
Local Notation place a := (@aer_contact_placed_measure R n 0 1 a).
Local Notation priced a rho P Q x u := (@aer_contact_average R n (G l)
  (measure_pushforward J (place a (tau rho P Q))) (x,u)).
Local Notation c := (@aer_far_coefficient R).
Local Notation deg := ((100* n.+1)%N%:R : R).

(** Source for [aer_signed_gaussian]: blueprint
    eq:ex:threshold-cells and eq:ct:separated-estimate.
    The letter a denotes the inverse m-dimensional
    volume factor. The parameter t is the current
    level. All measures are in unit coordinates. *)
Definition aer_signed_gaussian (B t0 : R) :=
  forall (a : R) (N H rho P Q D : measure) (q C Q0 : R)
    (x : X) (s t z : R) (u : X -> line),
  let b := 32* t* s in
  let T0 := t-16* L t in
  let v := x-d in
  let F := act N H P Q D q in
  0 < a -> 0 <= q -> 1 <= C -> C <= Q0 -> t0 <= t ->
  0 < s -> 2* b <= 1 -> s/t^+24 <= z <= s ->
  forall (mn : is_measure N) (rn : is_radon_measure N)
    (mh : is_measure H) (rh : is_radon_measure H),
  is_measure P -> is_radon_measure P -> is_measure Q -> is_radon_measure Q ->
  is_measure D -> is_radon_measure D -> (forall Z, (D Z <= P Z)%E) ->
  aer_total_variation (aer_mass_action mn rn mh rh q) rho ->
  is_measure (place a (tau rho P Q)) -> is_radon_measure (place a (tau rho P Q)) ->
  continuous u -> (forall y, 0 <= u y <= 1) -> (forall y, ~ patch y -> u y = 0) ->
  (forall y, mdist v y <= 1 -> u y = 1) ->
  priced a rho P Q x (2* z) <= B* E (-t) ->
  (forall w, @aer_inward_signed_weight R V v b w ->
    a* F C (c T0) w <= pow T0 (-deg)* E (-T0)* b^+n) ->
  a* F Q0 (c T0) (aer_local_gaussian v z u) <= (t^+24)^-1* E (-t).
End SignedGaussian.
