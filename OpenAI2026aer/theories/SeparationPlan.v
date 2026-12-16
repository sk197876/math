(** OpenAI (2026), Proposition 4.3. Descent on
    a normalised parameter ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricSubsetBackground
  CompactMetricSubset CompactMetricFiniteRadon SubtypeCompactHausdorff
  MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP
  MeasureSubsetIntegral MeasureScaleIntegral SummableRealFunctionUP
  MeasureIntegralUniqueness RadonMeasureUP RadonBorelRegularity
  MeasurePushforward ProperMapUP RadonProperPushforward
  RadonWeightedPushforwardIntegral OpenSubspaceMeasure
  SubspaceBorelRegularMeasure RestrictedIntegralIdentity
  PartialZeroExtension MeasureIntegralGraphEquivalence
  FunctionLatticeUP CompactSupportFunctionUP.
From Allard Require Import AllardRadonMeasures AllardWeakTopology
  AllardVarifoldScalings.
From OpenAI2026aer Require Import ContactProbability ContactRadon.

From Federer Require Import MetricClosedBalls EuclideanClosedBallCompact
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  InnerNormedTopology NormMetricScaleContinuity.
From OpenAI2026aer Require Import TotalVariation MassVariation
  ContactCombination GaussianKernel GaussianCutoff NearHitRates
  SeparationFloor SeparationEnvelope SeparationDepth InwardSignedWeight SeparationLineage.
From Federer Require Import StieltjesDistributionFunction DaniellIntegralUP MeasureBinaryAddition.

From Federer Require Import Hom RealPower RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP CircularTrigonometryUP CircularTrigonometrySealed.

From OpenAI2026aer Require Import SeparationRules.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section SeparationPlan.
Variables (R : realType) (n : nat).
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].

Variables j q : nat.
Local Notation listQ := ('I_q -> R_n R j)%type.
Local Notation cb := (@metric_closed_ball R V).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation test := (@aer_inward_signed_weight R V).
Local Notation measure := (set X -> \bar R).

Local Notation total := (@aer_contact_total R V).
Local Notation env := (@aer_separation_envelope R).
Local Notation rb := (@aer_separation_bottom R).
Local Notation price := (@aer_far_coefficient R).
Local Notation act := (@aer_contact_combination R V).

(** Source for [aer_separation_plan]: blueprint
    eq:ct:node-hypotheses to eq:ct:node-conclusion.
    All thresholds are independent of the measures
    and of the centre of the first ball. *)
Definition aer_separation_plan (D N J C A A1 Cg k J0 P H : R) :=
  forall (T b gamma : R) (Z : set X) (proj ref var tilt cost far : measure)
    (q0 a f : R) (maj : X -> R -> listQ -> Prop) (u : listQ)
    (mn : is_measure proj) (rn : is_radon_measure proj)
    (mh : is_measure ref) (rh : is_radon_measure ref),
    H <= L T -> (L T)^+201 <= b -> b <= T -> rb b T/T^+2 <= 1 ->
    0 <= gamma -> gamma <= E (-(k*T)) -> 0 < a -> 0 <= q0 -> 0 <= f ->
    aer_total_variation (aer_mass_action mn rn mh rh q0) var ->
    is_measure tilt -> is_radon_measure tilt ->
    is_measure cost -> is_radon_measure cost ->
    is_measure far -> is_radon_measure far ->
    (forall Y, (far Y <= tilt Y)%E) ->
    @aer_separation_refinement R n j q Z var tilt cost a D N J b T f maj u ->
    @aer_separation_small_rule R n j q Z proj ref var tilt cost far q0
      a D N J b T f maj u C A1 ->
    @aer_separation_scalar_rule R n Z var tilt cost a D N J b T A ->
    @aer_separation_variation_rule R n Z proj ref var tilt cost q0 a T
      mn rn mh rh Cg gamma J0 ->
    forall x0, cb x0 4 `<=` Z ->
    (a%:E * total var tilt cost (cb x0 4%R) <= (E (-T))%:E)%E ->
    maj x0 1 u -> forall w, test x0 1 w ->
    a*act proj ref tilt cost far q0 C (price T) w <= pow T (-P)*E (-T).
End SeparationPlan.
