(** OpenAI (2026), Lemma 5.1. A compact subset of the exception. *)
From mathcomp Require Import finmap.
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
  ContactRoom ContactGaussianComparison ContactThreshold.
From Federer Require Import CountablyClosedFamilyUP CenteredBallCoverUP
  FiniteCoverMeasureBounds.
From OpenAI2026aer Require Import ContactCover ContactBad ContactPacking.

From Federer Require Import RealSubsetIntegralGraph RestrictedIntegralIdentity
  RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP
  CharacteristicFunctionUP CharacteristicFunctionSealed.
From OpenAI2026aer Require Import ContactIntegrals ContactFarRadon.

From Federer Require Import EuclideanLebesgueDimensions EuclideanBallVolume
  EuclideanClosedBallVolume EuclideanLebesgueCompactInner RadonCompactApproximation
  RadonApproximationBounds CompactNormDomainRadius MetricOpenShrinking
  BorelFamilyBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section ExcessCore.
Variable R : realType.
Variable n : nat.
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation ball := (@metric_closed_ball R V).
Variable l : R.
Local Notation K := (@aer_contact_gaussian R n l).
Local Notation measure := (set X -> \bar R).
Local Notation F := (@aer_contact_average R n K).
Local Notation cube := (@aer_contact_cube R n l).
Local Notation room := (@aer_contact_room R n l).
Local Notation cell := (@aer_contact_cell R n l).
Local Notation P := (@aer_contact_packing_constant R n).
Local Notation B := (@aer_contact_ball_constant R n).
Local Notation M := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation rm := (@euclidean_lebesgue_radon R n).
Variable mu : measure.
Hypothesis fm : @aer_contact_finite_measure R V mu.
Hypothesis mr : is_radon_measure mu.
Variable D : set X.
Variable e : R.

(** Source for [aer_excess_core]: blueprint ex:bottom.
    The charge omitted by the compact part and the volume
    added by the open neighbourhood are both small. *)
Theorem aer_excess_core :
    borel_set D -> 0 < e ->
    exists (H U : set X) (d : R), H `<=` D /\ borel_set (D `\` H) /\ 0 < d /\
      (forall z y, H z -> mdist z y < d -> U y) /\
      (mu (D `\` H) < e%:E)%E /\ (M (U `\` H) < e%:E)%E /\
      @aer_contact_finite_measure R V (measure_restrict M (U `\` H)).
Proof.
move=> bd ep.
have mm := aer_contact_is_measure fm.
have fd := le_lt_trans (measure_mono mm (subsetT D)) (aer_contact_finite fm).
have [H [ch [sub pay]]] := @radon_compact_approximation R X mu mm mr D e
  (@aer_contact_borel_sets R V _ fm _ bd) fd ep.
have [U [ou [hu [fu extra]]]] := @radon_finite_open_error R X M hm rm H e
  (radon_compact_measurable hm rm ch) (radon_compact_finite rm ch) ep.
have each z (hz : H z) :
    exists r : R, 0 < r /\ forall y, mdist z y < r -> U y.
  have [r [rp close]] := metric_open_contains_closed_ball ou (hu z hz).
  exists r; split=> // y dy; exact (close _ (ltW dy)).
have [d [dp near]] := @metric_compact_uniform_domain_radius R V U H ch each.
have bh := closed_borel_set (compact_closed (@metric_hausdorff R V) ch).
exists H,U,d; split=> //; split; first exact (borel_family_difference
  (borel_sets_family X) bd bh).
split=> //; split=> //; split=> //; split=> //.
constructor.
- exact (measure_restrict_is_measure hm _).
- move=> A ba; apply: measure_restrict_measurable.
  exact (@borel_regular_borel_measurable R X M hm (radon_borel_regular hm rm) A ba).
by rewrite /measure_restrict setIT; exact (lt_trans extra (ltry e)).
Qed.

(** Source for [aer_excess_neighbourhood]: blueprint ex:bottom.
    The alternative uses the same radius for every centre. *)
Lemma aer_excess_neighbourhood (H U : set X) (d J s : R) x :
    (forall z y, H z -> mdist z y < d -> U y) ->
    J*s+s < d ->
    ball x s `<=` U \/ ball x (J*s) `<=` ~` H.
Proof.
move=> near dist; case: (pselect (exists z, ball x (J*s) z /\ H z)).
- move=> [z [close hz]]; left=> y byx.
  apply: (@near z y hz); apply: (le_lt_trans (metric_triangle z x y)).
  rewrite (metric_sym z x); exact (le_lt_trans (lerD close byx) dist).
by move=> out; right=> z bz hz; apply: out; exists z.
Qed.
End ExcessCore.
