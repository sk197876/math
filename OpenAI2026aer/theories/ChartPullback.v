(** OpenAI (2026), Lemma 2.5. Lift a test in coordinates
    to a Borel function on the ambient space. *)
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

From Federer Require Import CharacteristicBorel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChartPullback.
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
Local Notation line := (real_line_metric R).
Local Notation outer := [set x : X | N x < 4].
Local Notation chi := (@CharacteristicFunction.value R Y).
Local Notation laws := (@CharacteristicFunction.laws R Y).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Hypothesis sub : outer `<=` P.

(** Source for [aer_chart_open_image]: blueprint eq:lt:count-area.
    Intersect the compact image with the inverse image of
    the open ball under a continuous extension of the chart. *)
Lemma aer_chart_open_image : @borel_set Y (psi @` outer).
Proof.
have [p [c agree]] := aer_compact_coordinates chart cp pa.
have eq : psi @` outer = D `&` (p @^-1` outer).
  apply/seteqP; split.
  - move=> _ [x ux <-].
    have px := @sub _ ux.
    have dy : D (psi x) by exists x.
    by split=> //; rewrite /preimage /= (agree _ dy) (norm_coordinate_cancel chart (@pa _ px)).
  move=> y [dy uy].
  rewrite /preimage /= (agree _ dy) in uy.
  move: dy uy=> [x px <-]; rewrite (norm_coordinate_cancel chart (@pa _ px)).
  by move=> ux; exists x.
rewrite eq.
have cd := aer_chart_compact_image chart cp pa.
exact (borel_family_binary_intersection (borel_sets_family Y)
  (closed_borel_set (compact_closed (@metric_hausdorff R Y) cd))
  (open_borel_set ((continuousP _).1 c outer (@aer_scalar_ball_open R m 4)))).
Qed.

Variable g : E -> R.
(** Source for [aer_chart_lift]: blueprint eq:lt:count-area. *)
Definition aer_chart_lift (y : V) := chi D y * g (phi y).
Local Notation G := aer_chart_lift.

(** Source for [aer_chart_lift_on]: blueprint eq:lt:count-area. *)
Lemma aer_chart_lift_on y : D y -> G y = g (phi y).
Proof. by move=> dy; rewrite /G (characteristic_on_set (laws _) dy) mul1r. Qed.

(** Source for [aer_chart_lift_off]: blueprint eq:lt:count-area. *)
Lemma aer_chart_lift_off y : ~ D y -> G y = 0.
Proof. by move=> dy; rewrite /G (characteristic_off_set (laws _) dy) mul0r. Qed.

(** Source for [aer_chart_lift_borel]: blueprint eq:lt:count-area. *)
Lemma aer_chart_lift_borel :
  is_borel_function (g : X -> line) -> is_borel_function (G : Y -> line).
Proof.
move=> bg.
have [p [c agree]] := aer_compact_coordinates chart cp pa.
have eq : G = (fun y => chi D y * (g \o p) y).
  apply: funext=> y; rewrite /G /=; case: (pselect (D y))=> dy.
  - by rewrite (agree y dy).
  by rewrite (characteristic_off_set (laws _) dy) !mul0r.
have cd := aer_chart_compact_image chart cp pa.
have bd := closed_borel_set (compact_closed (@metric_hausdorff R Y) cd).
rewrite eq.
exact (borel_finite_real_product ((@borel_iff_characteristic_borel R Y D).1 bd)
  (borel_function_composition (continuous_borel_function c) bg)).
Qed.

(** Source for [aer_chart_lift_support]: blueprint eq:lt:count-area.
    The estimate involves the mass of the open image even if the
    support of the test meets the boundary of the ball. *)
Lemma aer_chart_lift_support (H0 : R) :
  0 <= H0 -> (forall x, `|g x| <= H0) -> (forall x, ~ outer x -> g x = 0) ->
  (forall y, `|G y| <= H0) /\ (forall y, ~ (psi @` outer) y -> G y = 0).
Proof.
move=> hn bound off; split=> y.
- case: (pselect (D y))=> dy.
  + by rewrite (aer_chart_lift_on dy).
  by rewrite (aer_chart_lift_off dy) normr0.
move=> no; case: (pselect (D y))=> dy; last exact (aer_chart_lift_off dy).
rewrite (aer_chart_lift_on dy); apply: off.
move: dy no=> [x px <-]; rewrite (norm_coordinate_cancel chart (@pa _ px)).
by move=> no ux; apply: no; exists x.
Qed.

(** Source for [aer_chart_lift_integral]: blueprint eq:lt:count-area
    and Federer 2.4.18(1), p. 90. *)
Lemma aer_chart_lift_integral (nu : set Y -> \bar R) (z : R) :
  is_measure nu -> measure_measurable nu D -> int nu G z ->
  int (measure_pushforward (phi : Y -> X) (measure_restrict nu D)) g z.
Proof.
move=> mn md gi.
have si := (@real_subset_integral_total R Y nu D (fun y => g (phi y)) G z%:E
  aer_chart_lift_on aer_chart_lift_off).2 gi.
apply: (@aer_real_pushforward R Y (measure_restrict nu D)
  (measure_restrict_is_measure mn D) X phi g z).
exact ((@restricted_integral_zero_extension_iff R Y nu mn D _ z%:E md).2 si).
Qed.
End ChartPullback.
