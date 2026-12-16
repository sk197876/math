(** OpenAI (2026), Lemma 2.5. Transfer the count and
    its integral to the chart. *)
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
From OpenAI2026aer Require Import CoordinateMass ReferenceDensity ReferencePatch CompactCoordinates
  ReferenceArea ChartPullback.

From Federer Require Import CharacteristicBorel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChartCount.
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
Local Notation int mu f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Hypothesis sub : outer `<=` P.
Variable count : V -> R.
Local Notation lift := (aer_chart_lift phi psi P).

(** Source for [aer_chart_count]: blueprint eq:lt:count-area.
    Extend the count in coordinates by zero. *)
Definition aer_chart_count (x : E) :=
  if pselect (outer x) then count (psi x) else 0.
Local Notation f := aer_chart_count.

(** Source for [aer_chart_count_on]: blueprint eq:lt:count-area. *)
Lemma aer_chart_count_on x : outer x -> f x = count (psi x).
Proof. by move=> ux; rewrite /f; case: pselect. Qed.

(** Source for [aer_chart_count_off]: blueprint eq:lt:count-area. *)
Lemma aer_chart_count_off x : ~ outer x -> f x = 0.
Proof. by move=> ux; rewrite /f; case: pselect. Qed.

(** Source for [aer_chart_count_natural]: blueprint eq:lt:count-exception. *)
Lemma aer_chart_count_natural :
  (forall y, (psi @` outer) y -> exists j : nat, count y = j%:R) ->
  forall x, exists j : nat, f x = j%:R.
Proof.
move=> ints x; case: (pselect (outer x))=> ux.
- rewrite (aer_chart_count_on ux); apply: ints; by exists x.
by exists 0%N; rewrite (aer_chart_count_off ux).
Qed.

(** Source for [aer_chart_count_test]: blueprint eq:lt:count-area.
    Transfer the signed weight, including the fibre count, by
    the injective chart area formula. *)
Lemma aer_chart_count_test (g : E -> R) (w : R) :
  (forall x, ~ outer x -> g x = 0) ->
  is_measure_subset_integral Ha S
    (real_total_integrand (fun y => lift g y * count y)) w%:E ->
  int vol (fun x => g x * a x * f x) w.
Proof.
move=> off si.
have ds : D `<=` S.
  by move=> _ [x px <-]; exact (norm_coordinate_backward_membership chart (@pa _ px)).1.
pose G y := lift g y * count y.
have go y (ny : ~ D y) : G y = 0.
  by rewrite /G (aer_chart_lift_off phi g ny) mul0r.
have gi : int Ha G w.
  apply: (@real_subset_integral_total R Y Ha S G G _ (fun _ _ => erefl) _).1 si.
  by move=> y ns; apply: go=> dy; exact (ns (ds y dy)).
pose b x := g x * f x.
have on y (dy : D y) : G y = b (phi y).
  rewrite /G /b (aer_chart_lift_on phi g dy).
  move: dy=> [x px <-]; rewrite (norm_coordinate_cancel chart (@pa _ px)).
  case: (pselect (outer x))=> ux.
  - by rewrite (aer_chart_count_on ux).
  by rewrite (off x ux) !mul0r.
have ii := (@real_subset_integral_total R Y Ha D (fun y => b (phi y)) G _ on go).2 gi.
have bi := aer_compact_coordinate_integral chart cp pa mh bh ii.
have ref := aer_reference_test chart cp pa cm dc dm sub.
have bo x (nx : ~ outer x) : b x = 0 by rewrite /b (off x nx) mul0r.
have wi := ref b w bo bi.
have eq : (fun x => g x * a x * f x) = (fun x => b x * a x).
  by apply: funext=> x; rewrite /b mulrAC.
by rewrite eq.
Qed.
(** Source for [aer_chart_count_comparison]: blueprint eq:lt:count-area.
    Use the comparison on the open image for the lifted test. *)
Lemma aer_chart_count_comparison (nu : set Y -> \bar R) (J0 : R) :
  is_measure nu -> measure_measurable nu D ->
  (forall (G : Y -> line) (H0 : R), is_borel_function G -> 0 <= H0 ->
    (forall y, `|G y| <= H0) -> (forall y, ~ (psi @` outer) y -> G y = 0) ->
    exists z w : R, [ /\ int nu G z, is_measure_subset_integral Ha S
      (real_total_integrand (fun y => G y * count y)) w%:E & `|z-w| <= J0*H0 ]) ->
  aer_scalar_area f (measure_pushforward (phi : Y -> X) (measure_restrict nu D)) a J0.
Proof.
move=> mn md cmp g H0 bg hn bound off.
have [lg lo] := aer_chart_lift_support chart pa hn bound off.
have bl := aer_chart_lift_borel chart cp pa bg.
have [z [w [zi wi bd]]] := cmp (lift g) H0 bl hn lg lo.
exists z,w; split=> //.
- exact (aer_chart_lift_integral mn md zi).
exact (aer_chart_count_test off wi).
Qed.
End ChartCount.
