(** OpenAI (2026), Lemma 2.5. The scaled reference
    measure in the working chart. *)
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

From Federer Require Import NormRegularityOperations ScalarNormalizationRegularity
  MeasureScaleBorelRegular MeasureScaleIntegral.
From OpenAI2026aer Require Import ReferenceArea ScalarScale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScaledPatch.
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
Variable c : R.
Hypothesis cp' : 0 < c.
Local Notation scaled := (measure_scale c mu).
Local Notation b := (fun x => c * a x).

(** Source for [aer_scaled_reciprocal]: blueprint lt:new-chart-volume.
    The reciprocal of the scaled Jacobian has class one
    on the coordinate domain. *)
Lemma aer_scaled_reciprocal :
  norm_class GN GA A (fun x => (b x)^-1) 1%N.
Proof.
have ca := aer_chart_volume_class chart cm dc dm.
have cb : norm_class GN GA A b 1%N := @norm_class_scale R E R^o N abs GN GA A a c 1 ca.
have nz x (ax : A x) : b x != 0.
  have ap := @aer_chart_volume_positive R m n S W A phi psi chart C M dc dm x ax.
  exact (lt0r_neq0 (mulr_gt0 cp' ap)).
exact (@norm_class_compose_on R E R^o R^o N abs abs GN GA GA A _ b
  (fun t => t^-1) 1 nz cb (scalar_reciprocal_norm_class R 1)).
Qed.

(** Source for [aer_scaled_reference]: blueprint eq:st:scaled-volume.
    The volume factor of the parametrisation in working
    coordinates is multiplied by the inverse volume scale. *)
Theorem aer_scaled_reference :
  outer `<=` P ->
  [ /\ is_measure scaled, is_radon_measure scaled, aer_scalar_reference b scaled &
    forall x, outer x -> {for x, continuous (fun y : X => ((b y)^-1 : line))} ].
Proof.
move=> sub.
have fd := aer_reference_area_finite chart cp pa cm dc dm.
have [mm _ fm rm] := aer_compact_coordinate_measure chart cp pa mh bh fd.
have [ms rs] := aer_scalar_scale_radon cp' mm rm fm.
split=> //.
- exact (aer_scalar_scale_reference cp' mm (aer_reference_test chart cp pa cm dc dm sub)).
move=> x ux.
exact (@aer_scalar_continuous_at R m A (fun y => (b y)^-1) x
  (norm_class_continuous aer_scaled_reciprocal) (@pa _ (sub x ux))).
Qed.
End ScaledPatch.
