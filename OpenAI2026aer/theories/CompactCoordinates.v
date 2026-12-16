(** OpenAI (2026), Lemma 2.5. Measures on a compact part of a chart. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactCoordinates.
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
Variable mu : set Y -> \bar R.
Hypotheses (mm : is_measure mu) (bm : is_borel_regular_measure mu)
  (fd : (mu D < +oo)%E).
Local Notation rho := (measure_pushforward (phi : Y -> X) (measure_restrict mu D)).

(** Source for [aer_compact_coordinates]: blueprint lt:new-chart-volume.
    Replace the forward chart on the compact image by a continuous
    map defined on the whole ambient space. *)
Lemma aer_compact_coordinates :
  exists p : Y -> X, continuous p /\ forall y, D y -> p y = phi y.
Proof.
have cd := aer_chart_compact_image chart cp pa.
have dw : D `<=` W.
  by move=> _ [x px <-]; exact: (norm_coordinate_backward_membership chart (@pa _ px)).2.
pose K := @Build_smooth_compact_set R V NV GV W D dw
  ((inner_norm_compact_topology_iff hB D).1 cd).
have cf := norm_class_lower (leqnSn 1) (norm_coordinate_class_forward chart).
have op y (wy : W y) := (norm_class_continuous cf wy).1.
have [p [O [_ [co [_ [lip [field [agree diff]]]]]]]] :=
  @class_one_compact_global_lipschitz_representative R n m W op K phi
    ((@norm_class_firstP R V E NV N GV GN W phi).1 cf).
have c : continuous (p : Y -> X).
  move=> y; exact: (@aer_euclidean_class_continuous R n m setT p y
    (norm_class_continuous ((@norm_class_firstP R V E NV N GV GN setT p).2 field)) I).
by exists p; split=> // y dy; exact (agree y (co y dy)).
Qed.

(** Source for [aer_compact_coordinate_measure]: blueprint lt:scalar.
    Both the projected weight and the reference area are finite
    on the compact image. *)
Lemma aer_compact_coordinate_measure :
  [ /\ is_measure rho, is_borel_regular_measure rho,
    (rho setT < +oo)%E & is_radon_measure rho ].
Proof.
have cd := aer_chart_compact_image chart cp pa.
have [p [c agree]] := aer_compact_coordinates.
have same : rho = measure_pushforward (p : Y -> X) (measure_restrict mu D).
  apply: funext=> B0; rewrite /measure_pushforward /measure_restrict.
  congr (mu _); apply/seteqP; split=> y [dy hy]; split=> //;
    by move: hy; rewrite /preimage /= (agree y dy).
rewrite same.
have [mr [br fr]] := @compact_finite_continuous_pushforward R Y X mu mm bm D p
  (@metric_hausdorff R X) cd fd c.
by split=> //; exact: (structure_euclidean_finite_borel_radon mr br fr).
Qed.

(** Source for [aer_compact_coordinate_mass]: blueprint eq:lt:count-area.
    This identity holds for every set in the coordinate space. *)
Lemma aer_compact_coordinate_mass (Z : set X) :
  rho Z = mu (psi @` (P `&` Z)).
Proof.
rewrite /measure_pushforward /measure_restrict.
congr (mu _); apply/seteqP; split.
- move=> y [[x px <-] hx].
  exists x=> //; split=> //.
  by rewrite /preimage /= (norm_coordinate_cancel chart (@pa _ px)) in hx.
move=> _ [x [px zx] <-]; split; first by exists x.
by rewrite /preimage /= (norm_coordinate_cancel chart (@pa _ px)).
Qed.

(** Source for [aer_compact_coordinate_integral]: blueprint
    eq:lt:count-area and Federer 2.4.18(1), p. 90. *)
Lemma aer_compact_coordinate_integral (g : E -> R) (z : R) :
  is_measure_subset_integral mu D (real_total_integrand (fun y => g (phi y))) z%:E ->
  is_measure_integral rho (real_total_integrand g) z%:E.
Proof.
move=> gi.
have cd := aer_chart_compact_image chart cp pa.
have md := borel_regular_borel_measurable mm bm
  (closed_borel_set (compact_closed (@metric_hausdorff R Y) cd)).
apply: (@aer_real_pushforward R Y (measure_restrict mu D)
  (measure_restrict_is_measure mm D) X phi g z).
exact ((@restricted_integral_zero_extension_iff R Y mu mm D _ z%:E md).2 gi).
Qed.
End CompactCoordinates.
