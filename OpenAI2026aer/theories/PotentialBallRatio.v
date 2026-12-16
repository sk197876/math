(** OpenAI (2026), Lemma 2.4. The centred ball ratio at points
    of finite Lebesgue derivate. *)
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
From OpenAI2026aer Require Import PotentialMeasure PotentialSigned PotentialDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PotentialBallRatio.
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
Variable P : meas.
Local Notation nu := (mu P).
Local Notation mn := (aer_measure_law P).
Local Notation bn := (aer_measure_regular P).
Local Notation balls := (@centered_closed_ball_relation R X).
Local Notation D := (measure_derivate nu vol balls).
Local Notation good x b := (partial_function_graph D x b%:E).
Local Notation mass_on A := (fine (nu A)).

(** Source for [aer_mass_on]: blueprint lt:potential.
    The mass of any set is a finite real number. *)
Lemma aer_mass_on (A : set X) : nu A = (mass_on A)%:E.
Proof.
symmetry; apply: fineK; rewrite (ge0_fin_numE (measure_nonnegative mn _)).
apply: (le_lt_trans (measure_mono mn (subsetT A))).
by rewrite (aer_mass_value P) ltry.
Qed.

(** Source for [aer_ball_ratio]: Federer 2.9.5, p. 154, and
    blueprint lt:potential. Use the diameter upper bound for
    the closed balls in the centred relation. *)
Lemma aer_ball_ratio (x : V) (b t : R) :
  good x b -> 0 < t ->
  exists d, 0 < d /\ forall r : R, 0 < r -> r < d ->
    `|mass_on (B x r) / (omega * r^+m) - b| < t.
Proof.
move=> db tp.
have [d [dp near]] := @covering_finite_limit_small_values R X balls
  (measure_ratio_function nu vol) x b t db tp.
exists (d/3); split; first by rewrite divr_gt0 // ltr0n.
move=> r rp small.
have rd : (extended_metric_diameter (B x r) < d%:E)%E.
  have bd : (extended_metric_diameter (B x r) <= (r+r)%:E)%E.
    apply: (metric_diameter_least (extended_metric_diameter_specification _)).
    - by rewrite lee_fin addr_ge0 ?ltW.
    by move=> y z hy hz; rewrite lee_fin; exact (metric_closed_ball_diameter_bound hy hz).
  apply: (le_lt_trans bd); rewrite lte_fin; lra.
have rv := euclidean_closed_ball_normalized_volume x (ltW rp).
have pos := mulr_gt0 (euclidean_unit_ball_volumeE R m).2 (exprn_gt0 m rp).
have graph : partial_function_graph (measure_ratio_function nu vol)
    (B x r) (mass_on (B x r)/(omega * r^+m))%:E.
  have vp : (0 < vol (B x r))%E by rewrite rv lte_fin.
  have vf : vol (B x r) \is a fin_num by rewrite rv fin_numE.
  have gr := @measure_ratio_positive_finite_denominator R X nu vol (B x r) vp vf.
  by rewrite (aer_mass_on (B x r)) rv inver (gt_eqF pos) -EFinM in gr.
have rel : balls x (B x r) by exists r.
have [lo hi] := near _ _ rel rd graph.
rewrite ltr_norml; apply/andP; move: lo hi; rewrite !lte_fin; lra.
Qed.

(** Source for [aer_ball_error]: blueprint lt:potential.
    Clear the denominator in the density comparison. *)
Lemma aer_ball_error (x : V) (b t : R) :
  good x b -> 0 < t ->
  exists d, 0 < d /\ forall r : R, 0 < r -> r < d ->
    `|mass_on (B x r) - b * (omega * r^+m)| <= t * (omega * r^+m).
Proof.
move=> db tp.
have [d [dp near]] := aer_ball_ratio db tp.
exists d; split=> // r rp small.
have pos := mulr_gt0 (euclidean_unit_ball_volumeE R m).2 (exprn_gt0 m rp).
move: (ler_wpM2r (ltW pos) (ltW (near r rp small))).
by rewrite -{2}(ger0_norm (ltW pos)) -normrM mulrBl divfK ?(gt_eqF pos).
Qed.

End PotentialBallRatio.
