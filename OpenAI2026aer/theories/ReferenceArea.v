(** OpenAI (2026), Lemma 2.5. Area in the reference chart. *)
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

From Federer Require Import BVCurveMeasurable BorelMeasureAgreement EuclideanLebesgueCompactInner
  StieltjesDaniellIntegral PartialZeroExtension BorelFamilyBasic.
From OpenAI2026aer Require Import RealIntegrals.

From Federer Require Import TensorUP Hom Bilinear InnerProductUP
  EuclideanHomOperator EuclideanLinearJacobian EuclideanLinearMaps NormCoordinateSystemUP
  ContinuousOperatorUP NormOperatorNormUP NormRegularityOperations
  SmoothCompactSet InnerNormTopologyAdapters MetricSubsetBackground.
From Federer Require Import MeasureRestriction MeasurePushforward RestrictedIntegralIdentity
  CompactFiniteMeasurePushforward StructureEuclideanFiniteRadon
  ClassOneCompactGlobalLipschitzRepresentative.
From OpenAI2026aer Require Import BundleCut CoordinateTest CoordinateGradient.

From Federer Require Import EuclideanClosedSupportTubeNorm.

From Federer Require Import HausdorffMeasure HausdorffClosedCoverAgreement.
From OpenAI2026aer Require Import CoordinateMass ReferenceDensity ReferencePatch CompactCoordinates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ReferenceArea.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R m).
Local Notation V := (R_n R n).
Local Notation H := (Hom E V).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hA).
Local Notation GN := (inner_norm_real_norm hA).
Local Notation ON := (@euclidean_operator_norm R m n).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation J := (@euclidean_linear_jacobian R m n m).
Local Notation NV := (inner_norm hB).
Local Notation GV := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hA).
Local Notation Y := (inner_metric_space hB).
Local Notation OI := (@euclidean_operator_norm R n m).
Local Notation GI := (@euclidean_operator_norm_is_norm R n m).
Local Notation op d s := (continuous_operator_norm_laws
  (@euclidean_hom_operator_space R d s)).
Variables (S W : set Y) (A : set X) (phi : V -> E) (psi : E -> V).
Hypothesis chart : is_norm_coordinate_system GV GN S W A phi psi 2%N.
Variable P : set X.
Hypotheses (cp : compact P) (pa : P `<=` A).
Local Notation D := (psi @` P).
Variables (C : V -> Hom V E) (M : E -> H).
Hypotheses (cm : norm_class GN GO A M 1%N)
  (dc : forall y, W y -> has_norm_differential NV N W phi y (C y))
  (dm : forall x, A x -> has_norm_differential N NV A psi x (M x)).
Local Notation line := (real_line_metric R).
Local Notation a := (fun x => J (M x)).
Local Notation h := (aer_reference_weight P a).
Local Notation Ha := (@hausdorff_measure R Y m).
Local Notation mh := (@hausdorff_measure_is_measure R Y m).
Local Notation bh := (@hausdorff_measure_borel_regular R Y m).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation wt f := (measure_with_density vol (real_total_integrand f)).
Local Notation mu := (measure_pushforward (phi : Y -> X) (measure_restrict Ha D)).
Local Notation outer := [set x : X | N x < 4].

(** Source for [aer_reference_continuous]: blueprint lt:new-chart-volume. *)
Lemma aer_reference_continuous x :
  P x -> {for x, continuous (a : X -> line)}.
Proof.
move=> px.
have cl := aer_chart_volume_class chart cm dc dm.
exact (@aer_scalar_continuous_at R m A a x (norm_class_continuous cl) (@pa _ px)).
Qed.

(** Source for [aer_reference_positive]: blueprint lt:new-chart-volume. *)
Lemma aer_reference_positive x : P x -> 0 <= a x.
Proof.
move=> px.
exact (ltW (@aer_chart_volume_positive R m n S W A phi psi chart C M dc dm x (@pa _ px))).
Qed.

(** Source for [aer_reference_area_finite]: blueprint eq:lt:count-area.
    Apply the injective area formula on the compact set P. *)
Lemma aer_reference_area_finite : (Ha D < +oo)%E.
Proof.
have bp := closed_borel_set (compact_closed (@metric_hausdorff R X) cp).
have area := aer_chart_subset_area chart dm cp pa bp (@subset_refl X P).
have [b bi] := aer_reference_weight_summable cp aer_reference_continuous.
have whole := (@real_subset_integral_total R X vol P a h _ (@aer_reference_weight_on R m P a)
  (@aer_reference_weight_off R m P a)).1 area.
by rewrite (measure_integral_unique whole bi) ltry.
Qed.

(** Source for [aer_reference_area]: blueprint eq:lt:count-area.
    In coordinates the reference measure has the Jacobian
    as its density on P and vanishes elsewhere. *)
Theorem aer_reference_area :
  [ /\ is_measure mu, is_radon_measure mu & mu = wt h ].
Proof.
have [mm bm fm rm] := aer_compact_coordinate_measure chart cp pa mh bh
  aer_reference_area_finite.
split=> //.
apply: (aer_reference_measure_eq cp aer_reference_continuous aer_reference_positive mm bm)=> Z bz.
rewrite (aer_compact_coordinate_mass chart pa).
have bp := closed_borel_set (compact_closed (@metric_hausdorff R X) cp).
have bi := borel_family_binary_intersection (borel_sets_family X) bp bz.
exact (aer_chart_subset_area chart dm cp pa bi (@subIsetl X P Z)).
Qed.

(** Source for [aer_reference_test]: blueprint eq:lt:count-area.
    The choice of compact extension does not affect a weight
    which vanishes off the open ball. *)
Lemma aer_reference_test : outer `<=` P -> aer_scalar_reference a mu.
Proof.
move=> sub; have [_ _ ->] := aer_reference_area.
have sh := aer_reference_weight_summable cp aer_reference_continuous.
have hn := aer_reference_weight_nonnegative aer_reference_positive.
apply: (aer_density_reference sh hn)=> x ux.
exact (aer_reference_weight_on a (sub x ux)).
Qed.
End ReferenceArea.
