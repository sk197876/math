(** OpenAI (2026), Proposition 4.3. The four local
    estimates used in the induction. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section SeparationRules.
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
Variables (Z : set X) (proj ref var tilt cost far : measure) (q0 : R).
Variables (a D N J b T f : R) (maj : X -> R -> listQ -> Prop) (u : listQ).
Local Notation tau := (@aer_contact_total R V var tilt cost).
Local Notation env := (@aer_separation_envelope R J T).
Local Notation rb := (@aer_separation_bottom R b T).
Local Notation d := (E (-T)).
Local Notation mass := (fun Y => (a%:E * tau Y)%E).
Local Notation budget := (fun x r => fine (mass (cb x (4*r)))+d*r^+n).
Local Notation node := (@aer_separation_node R n j q Z tau a D J b T f maj u).
Local Notation depth := (@aer_separation_depth R N T).
Local Notation limit := (pow T (10*N)*rb).
Local Notation c := (@aer_far_coefficient R T).
Local Notation act C := (@aer_contact_combination R V proj ref tilt cost far q0 C c).
Local Notation val0 := (@radon_value R V).
Local Notation deriv := (@has_real_curve_derivative R).
Local Notation energy := (fun Y => (tilt Y + cost Y)%E).
Local Notation charge g := (a*(val0 var g+val0 tilt g+val0 cost g)).

(** Source for [aer_separation_refinement]: blueprint
    eq:ct:node-hypotheses and eq:ct:motion-budget. The path
    condition is used to carry a matched list to the child. *)
Definition aer_separation_refinement :=
  forall i x r y s, (i < depth)%N -> node i x r -> mdist x y <= 2*r ->
  d <= s -> 2*s <= r -> rb/T^+2 <= s -> rb/T^+4 <= s ->
  (forall z t, s <= t <= r ->
    cb z (4*t) `<=` (cb x (4*r) `&` cb y (8*t)) ->
    (mass (cb z (4*t)%R) <= (D*t^+n*env ((2*i)%N).+2 t)%:E)%E) ->
  node i.+1 y s.

(** Source for [aer_separation_small_rule]: blueprint
    eq:ct:bottom-sup and eq:ct:node-conclusion. The small
    balls are estimated by the induction on multiplicity. *)
Definition aer_separation_small_rule (C A : R) :=
  forall i, (i <= depth)%N -> forall x r, node i x r -> r <= limit ->
    forall w, test x r w ->
      a*act C w <= A*E (-((L T)^+3))*budget x r.

(** Source for [aer_separation_scalar_rule]: blueprint
    eq:ct:nearhit-scalar. The scalar estimate is needed
    only on a cell whose twentyfold enlargement is in Z. *)
Definition aer_separation_scalar_rule (A : R) :=
  forall i z s, (i <= 2*depth+4)%N -> rb/T^+4 <= s -> 0 < s -> 20*s <= 1 ->
    cb z (20*s) `<=` Z ->
    (mass (cb z (20*s)) <= (D*s^+n*env i s)%:E)%E ->
    (mass (cb z s) <= A%:E * (a%:E * energy (cb z (20*s))))%E.

Variables (mn : is_measure proj) (rn : is_radon_measure proj)
  (mh : is_measure ref) (rh : is_radon_measure ref).
Local Notation signed := (aer_mass_action mn rn mh rh q0).

(** Source for [aer_separation_variation_rule]: blueprint
    eq:ct:nearhit-bank and eq:lt:gaussian-curved. The
    charge is evaluated on the measure in the original
    chart with the two weights from Lemma 2.9. *)
Definition aer_separation_variation_rule (Cg gamma J0 : R) :=
  forall y r g eta df, 0 < r -> r <= 1 ->
  aer_chart_cutoff y Z r g eta df ->
  forall s, 0 < s -> T*s <= r ->
  let W := aer_gaussian_weight y s in
  let G := fun v => aer_local_gaussian y v g in
  let M := fun v => a*signed (G v) in
  forall z, Cg*gamma*charge (W g)+J0*charge (W eta) <= z ->
    exists v0, deriv (fun v => v^+2*M v) s v0 /\
      s*(2*M s-a*val0 tilt (G s)-z) <= v0.
End SeparationRules.
