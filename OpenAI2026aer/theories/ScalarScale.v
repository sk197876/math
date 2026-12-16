(** OpenAI (2026), Lemma 2.5. Normalisation by the
    inverse of the m-th power of the working radius. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls RealNormUP NormMetric
  NormDifferentialUP NormClassOneUP NormRegularity HilbertFormCompactness
  FiniteNormEquivalence EuclideanLebesgueDimensions EuclideanBallVolume
  MeasureUP MeasureBasic MeasureIntegralUP MeasureAlmostUP SummableRealFunctionUP
  CompactSupportFunctionUP RadonMeasureUP RadonCompactScalarIntegral.
From CalderonZygmund1952 Require Import CompactPartial.
From Federer Require Import FiniteDensityIntegralTransformation CountablyMeasurableBasic
  MeasureDensityUP MeasureDensity RealFiniteDensityIntegral MeasureIntegralGraphEquivalence
  PartialFunctionUP MeasureSubsetIntegral RealSubsetIntegralGraph SummableDensityMass
  MeasureAlmostBasic.
From OpenAI2026aer Require Import PotentialMeasure PotentialSigned PotentialDensity
  PotentialGradient PotentialWeakSum CountMeasure CountAction CountPotential
  PotentialProfile GradientRow GradientData CountGradient CountVariation CountConclusion ScalarArea ScalarTests CountBall ScalarVolume.
From Federer Require Import BorelContinuousRegion.
From Federer Require Import RealTotalCharacteristicBounds CharacteristicFunctionUP
  CharacteristicFunctionSealed MeasureCharacteristicIntegral EuclideanClosedBallCompact
  RadonBorelRegularity BorelRegularMeasureUP.
From Federer Require Import RealMetricBackground BorelFunctionUP BorelFunctionBasic
  BorelFiniteRealProduct TopologicalBorel NormClassZeroTopology ScalarSignBorel
  EuclideanDistributionMeasureContext MeasureIntegralUniqueness.

From Federer Require Import MeasureScaleIntegral MeasureScaleBorelRegular
  StructureEuclideanFiniteRadon SummableRealArithmetic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScalarScale.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation V := (R_n R m).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation int f b := (is_measure_integral vol (real_total_integrand f) b%:E).
Local Notation mv := (euclidean_lebesgue_is_measure R m).
Local Notation bv := (euclidean_lebesgue_borel_regular R m).
Local Notation W := (omega * (2:R)^+m).
Local Notation U b := [set x : X | N x < b].
Local Notation inner := (U (2:R)%R).
Local Notation outer := (U (4:R)%R).

Local Notation sm f := (summable_real_functions vol f).
Local Notation wt f := (measure_with_density vol (real_total_integrand f)).
Local Notation intm mu g z := (is_measure_integral mu (real_total_integrand g) z%:E).

Variable c : R.
Hypothesis cp : 0 < c.
Variable mu : set X -> \bar R.
Hypothesis mm : is_measure mu.
Local Notation scaled := (measure_scale c mu).

(** Source for [aer_scalar_scale_radon]: blueprint eq:st:scaled-measures.
    Use finiteness of both measures on the compact patch. *)
Lemma aer_scalar_scale_radon :
  is_radon_measure mu -> (mu setT < +oo)%E ->
  is_measure scaled /\ is_radon_measure scaled.
Proof.
move=> rm fm.
have ms := measure_scale_is_measure mm cp.
have bs := measure_scale_borel_regular mm cp (radon_borel_regular mm rm).
have fs : (scaled setT < +oo)%E := (measure_scale_finite mm cp setT).2 fm.
exact (conj ms (structure_euclidean_finite_borel_radon ms bs fs)).
Qed.

(** Source for [aer_scalar_scale_integral]: blueprint eq:st:scaled-daniell.
    Write the measure scaling law with real values on both sides. *)
Lemma aer_scalar_scale_integral (g : V -> R) (z : R) :
  intm mu g z -> intm scaled g (c*z).
Proof.
by move=> gi; rewrite EFinM; exact (measure_scale_integral mm cp gi).
Qed.

Variable a : V -> R.
Local Notation b := (fun x => c * a x).

(** Source for [aer_scalar_scale_reference]: blueprint eq:st:scaled-volume.
    Scale the two sides of the chart integral equally. *)
Lemma aer_scalar_scale_reference :
  aer_scalar_reference a mu -> aer_scalar_reference b scaled.
Proof.
move=> ref g z off gi.
have ip : 0 < c^-1 by rewrite invr_gt0.
have mi := measure_scale_integral (measure_scale_is_measure mm cp) ip gi.
rewrite (measure_scale_inverse _ cp) -EFinM in mi.
have hi := real_total_integral_scale mv c (ref g _ off mi).
rewrite mulrA (mulfV (lt0r_neq0 cp)) mul1r in hi.
have eq : (fun x => g x * b x) = (fun x => c * (g x * a x)).
  by apply: funext=> x; rewrite mulrCA.
by rewrite eq.
Qed.

(** Source for [aer_scalar_scale_area]: blueprint eq:lt:count-area.
    The area error acquires the same factor as the measures. *)
Lemma aer_scalar_scale_area (f : V -> R) (J E : R) :
  aer_scalar_area f mu a (J*E) -> aer_scalar_area f scaled b (J*(c*E)).
Proof.
move=> area g H bg hn bound off.
have [z [w [zi wi bd]]] := area g H bg hn bound off.
exists (c*z),(c*w); split; first exact (aer_scalar_scale_integral zi).
- have eq : (fun x => g x * b x * f x) = (fun x => c * (g x * a x * f x)).
    by apply: funext=> x; rewrite !mulrA (mulrC (g x) c).
  rewrite eq; exact (real_total_integral_scale mv c wi).
rewrite -mulrBr normrM (gtr0_norm cp) (mulrCA J c) -!mulrA.
by rewrite (mulrA J E H); exact (ler_wpM2l (ltW cp) bd).
Qed.

(** Source for [aer_scalar_scale_divergence]: blueprint lt:new-chart-volume.
    The factor in the denominator of the divergence cancels
    the factor in the projected measure. *)
Lemma aer_scalar_scale_divergence (D : R) :
  aer_divergence_inequality mu a D -> aer_divergence_inequality scaled b D.
Proof.
move=> div i p u s H hs test.
have [z [zi bd]] := div i p u s H hs test.
exists z; split=> //.
have hi := aer_scalar_scale_integral (real_total_integral_scale mm c^-1 zi).
rewrite mulrA (mulfV (lt0r_neq0 cp)) mul1r in hi.
have eq : (fun x => u i x / b x) = (fun x => c^-1 * (u i x / a x)).
  by apply: funext=> x; rewrite invfM mulrCA.
by rewrite eq.
Qed.
End ScalarScale.
