(** OpenAI (2026), Lemma 5.3. Uniform choice of the Gaussian threshold. *)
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

From OpenAI2026aer Require Import InwardSignedWeight NearHitRates ExcessUnitTests SignedGaussian SignedGaussianCut
  SignedBellLevel SignedBellRatio SignedBellPrice.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.


Section SignedGaussianUniform.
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

Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation Z0 := (pow (2* pi) (-(n%:R/2))).
Local Notation E1 := (4* E 1).

(** Source for [aer_signed_gaussian_uniform]: blueprint
    eq:ex:threshold-cells and eq:ct:separated-estimate.
    The same threshold works throughout the interval
    and for all larger curvature coefficients. *)
Theorem aer_signed_gaussian_uniform B :
    exists t0 : R, 1 < t0 /\ @aer_signed_gaussian R n B t0.
Proof.
pose t0 := Num.max (E 256) (Num.max (2* Z0* E1) (4*2^+n* B)).
have lower : 256 <= E 256 by have := real_exponential_tangent laws 256; lra.
exists t0; split; first by rewrite /t0 lt_max; apply/orP; left; lra.
move=> a N H rho P Q D q C Q0 x s t z u b T v F
  ap qn c1 cq late sp half range0 mn rn mh rh mp pr mq rq md rd far
  tv mt rt cu values off on high sep.
move: late; rewrite /t0 !ge_max=> /andP[large /andP[p1 p2]].
have big : 32 <= t := le_trans (ltac:(by rewrite ler_nat) : (32:R) <= 256)
  (le_trans lower large).
have tp : 0 < t := lt_le_trans (ltr0n R 32) big.
have lg : 256 <= L t by rewrite -real_exponential_order
  (real_exponential_logarithm laws tp).
have [_ _ _ ct _] := @aer_signed_bell_level R t tp lg.
have [zp zb first last0] := @aer_signed_bell_ratio R t s z big sp range0.
have bp := lt_le_trans zp zb.
have b1 := le_trans (ler_peMl (ltW bp) (ler1n R 2)) half.
have a0 := @aer_signed_gaussian_cut R n a N H rho P Q D q C Q0 x s t z u ap qn
  mn rn mh rh mp pr mq rq tv mt rt cu values off (le_trans ler01 c1) cq ct
  zp zb b1 md rd far on _ _ high sep.
have u0 := @aer_signed_bell_price R n t z b tp lg p1 zp bp last0.
have u1 := @aer_signed_bell_remainder R n t z b B tp lg p2 first.
apply: (le_trans a0); apply: (le_trans (lerD u0 u1)).
have halves (p : R) : p/2+p/2 <= p.
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; field.
exact (halves _).
Qed.
End SignedGaussianUniform.
