(** OpenAI (2026), Lemma 2.5. A fixed Lipschitz cutoff for
    the mass estimate on the inner ball. *)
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
  LocalPotential CountGap CountSelection CountPropagation CountCriterion CountPotential CountBall.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CountCutoff.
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
Local Notation valL := (@aer_integral_value R m vol).
Local Notation W := (omega * (2:R)^+m).
Local Notation clamp := (@cubical_clamp R).

(** Source for [aer_count_cutoff]: blueprint eq:lt:scalar-mass.
    The cutoff decreases linearly between radii one and three
    halves. Lipschitz continuity suffices by approximation. *)
Definition aer_count_cutoff (x : V) := (1+clamp (5-4*N x))/2.
Local Notation p := aer_count_cutoff.

(** Source for [aer_count_cutoff_bounds]: blueprint eq:lt:scalar-mass. *)
Lemma aer_count_cutoff_bounds x : 0 <= p x <= 1.
Proof.
have := cubical_clamp_bound (5-4*N x).
rewrite /aer_count_cutoff ler_norml; move/andP=> [lo hi].
by apply/andP; split; lra.
Qed.

(** Source for [aer_count_cutoff_inner]: blueprint eq:lt:scalar-mass. *)
Lemma aer_count_cutoff_inner x : N x <= 1 -> p x = 1.
Proof.
move=> le; have high : 1 <= 5-4*N x by lra.
by rewrite /aer_count_cutoff (cubical_clamp_ge1 high); lra.
Qed.

(** Source for [aer_count_cutoff_off]: blueprint eq:lt:scalar-mass. *)
Lemma aer_count_cutoff_off : cz_supported (3/2) p.
Proof.
move=> x far; have low : 5-4*N x <= -1 by lra.
by rewrite /aer_count_cutoff (cubical_clamp_le1 low) subrr mul0r.
Qed.

(** Source for [aer_count_cutoff_lipschitz]: blueprint eq:lt:scalar-mass.
    Truncation does not increase the difference of the arguments. *)
Lemma aer_count_cutoff_lipschitz x y : `|p x-p y| <= 2*N (x-y).
Proof.
have tri := inner_norm_triangle hB (x-y) y.
have rev := inner_norm_triangle hB (y-x) x.
rewrite !subrK in tri rev.
rewrite -(inner_normN hB (y-x)) opprB in rev.
have bd := cubical_clamp_lipschitz (5-4*N x) (5-4*N y).
have le : `|5-4*N x-(5-4*N y)| <= 4*N (x-y).
  by clear bd; rewrite ler_norml; apply/andP; split; lra.
move: (le_trans bd le); clear bd le tri rev.
rewrite /aer_count_cutoff !ler_norml; move/andP=> [lo hi].
by apply/andP; split; lra.
Qed.

(** Source for [aer_count_cutoff_continuous]: blueprint eq:lt:scalar-mass. *)
Lemma aer_count_cutoff_continuous : cont p.
Proof.
move=> x _; split.
- by exists 1; split=> //; exact: ltr01.
move=> t tp; exists (t/2); split; first by rewrite divr_gt0 // ltr0n.
move=> y _ small; apply: (le_lt_trans (aer_count_cutoff_lipschitz (x+y) x)).
by rewrite [x+y]addrC addrK mulrC -ltr_pdivlMr // ltr0n.
Qed.

(** Source for [aer_count_cutoff_volume]: blueprint eq:lt:scalar-mass.
    Bound the absolute integral by the volume of the doubled ball. *)
Lemma aer_count_cutoff_volume : `|valL p| <= W.
Proof.
have [b bi] := cz_compact_integral aer_count_cutoff_continuous aer_count_cutoff_off.
have bm := borel_regular_borel_measurable mv (euclidean_lebesgue_borel_regular R m)
  (closed_borel_set (@metric_closed_ball_closed R X 0 2)).
have mi := cz_constant_integral mv 1 bm (euclidean_closed_ball_normalized_volume 0 (ler0n R 2)).
rewrite mul1r in mi; rewrite (aer_integral_value_eq bi).
apply: (cz_integral_bound mv bi mi)=> x.
have [lo hi] := andP (aer_count_cutoff_bounds x).
rewrite (ger0_norm lo) mul1r.
case: (pselect (B 0 2 x))=> bx.
- by rewrite (characteristic_on_set (@CharacteristicFunction.laws R X _) bx).
have far : 2 < N x.
  rewrite ltNge; apply/negP=> nx; apply: bx.
  by rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE subr0.
have far' : 3/2 < N x by lra.
by rewrite (aer_count_cutoff_off far') (characteristic_off_set (@CharacteristicFunction.laws R X _) bx).
Qed.
End CountCutoff.
