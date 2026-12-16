(** OpenAI (2026), Proposition 4.3. Returning to
    the physical chart after the descent. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  SummableRealFunctionUP FiniteSignedRealIntegral MeasureIntegralUniqueness
  RadonCompactScalarIntegral CompactSupportFunctionUP.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm InnerNormInequalities RealNormUP NormMetric InnerNormTopologyAdapters
  NormClassZeroTopology NormDifferentialUP NormClassOneUP NormRegularity
  HilbertFormCompactness MetricClosedBalls EuclideanClosedBallCompact CoveringFamilyUP
  MeasureScaleIntegral MeasureRestriction MeasurePushforward RestrictedIntegralIdentity
  RadonBorelRegularity BorelRegularMeasureUP TopologicalBorel
  NormCoordinateSystemUP TensorUP Hom MeasureSubsetIntegral RealMetricBackground
  RealSubsetIntegralGraph.
From OpenAI2026aer Require Import BaseDilation DilationBall CoordinateGradient MassVariation
  VariationOpen ScalarSelection ScalarScale RealIntegrals CompactCoordinates.
From OpenAI2026aer Require Import TotalVariation VariationTest.

From Federer Require Import NormMetricScaleContinuity.
From OpenAI2026aer Require Import InwardSignedWeight SeparationDilation ContactCombination.

From Allard Require Import AllardRadonMeasures AllardWeakTopology.

From Federer Require Import ProperMapUP RadonProperPushforward.
From OpenAI2026aer Require Import SeparationIsomorphism SeparationActionTransfer
  SeparationCoordinates.

From Federer Require Import RealExponentialUP RealExponentialSealed RealExponentialLaws RealPower.
From OpenAI2026aer Require Import SeparationEnvelope NearHitRates SeparationRules
  SeparationPlan SeparationCoordinateTransport SeparationUnitBall.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationPlanApplication.
Variables (R : realType) (n m : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation N := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation B := (@metric_open_ball R Y).
Local Notation C := (@metric_closed_ball R Y).
Variables (a : T) (s : R).
Hypothesis sp : 0 < s.
Local Notation F := (aer_base_dilation a s).
Local Notation G := (aer_base_inverse a s).
Local Notation measure := (set Y -> \bar R).
Local Notation value := (@radon_value R Y).
Local Notation push u := (measure_pushforward (G : Y -> Y) u).
Local Notation act := (@aer_contact_combination R [the metricType R of Y]).

Local Notation fg := (@aer_base_dilationK R T a s sp).
Local Notation gf := (@aer_base_inverseK R T a s sp).
Local Notation unit := (C 0 4).
Local Notation scale := ((s^+m)^-1).
Local Notation total := (@aer_contact_total R [the metricType R of Y]).
Local Notation test := (@aer_inward_signed_weight R Y).
Local Notation L := (@RealExponential.logarithm R).
Local Notation pow := (@real_power R).
Local Notation exp0 := (@RealExponential.exponential R).
Local Notation rb := (@aer_separation_bottom R).
Local Notation price := (@aer_far_coefficient R).

Variables (j q : nat) (D N0 J K A A1 Cg k J0 P0 H0 : R).
Local Notation listQ := ('I_q -> R_n R j)%type.
Local Notation plan := (@aer_separation_plan R m j q D N0 J K A A1 Cg k J0 P0 H0).
Variables (rho M H P Q far : measure).
Hypotheses (mm : is_measure M) (rm : is_radon_measure M)
  (mh : is_measure H) (rh : is_radon_measure H)
  (mp : is_measure P) (pr : is_radon_measure P)
  (mq : is_measure Q) (rq : is_radon_measure Q)
  (md : is_measure far) (rd : is_radon_measure far).
Hypotheses (tv : aer_total_variation (aer_mass_action mm rm mh rh q%:R) rho)
  (sub : forall Z, (far Z <= P Z)%E).

(** Source for [aer_separation_plan_application]: blueprint
    eq:ct:separated-estimate. Apply the descent to the
    five transported measures. Only the normalisation
    of the mass depends on the physical radius. *)
Theorem aer_separation_plan_application (t b gamma : R) (Z : set Y)
    (f : R) (good : Y -> R -> listQ -> Prop) (u : listQ) :
  plan -> H0 <= L t -> (L t)^+201 <= b -> b <= t -> rb b t / t^+2 <= 1 ->
  0 <= gamma -> gamma <= exp0 (-(k*t)) -> 0 <= f ->
  unit `<=` Z -> (total rho P Q (C a (4*s)%R) <= (exp0 (-t)*s^+m)%:E)%E ->
  good 0 1 u ->
  @aer_separation_refinement R m j q Z (push rho) (push P) (push Q)
    scale D N0 J b t f good u ->
  @aer_separation_small_rule R m j q Z (push M) (push H) (push rho)
    (push P) (push Q) (push far) q%:R scale D N0 J b t f good u K A1 ->
  @aer_separation_scalar_rule R m Z (push rho) (push P) (push Q) scale D N0 J b t A ->
  (forall (mn : is_measure (push M)) (rn : is_radon_measure (push M))
    (mr : is_measure (push H)) (rr : is_radon_measure (push H)),
    aer_total_variation (aer_mass_action mn rn mr rr q%:R) (push rho) ->
    @aer_separation_variation_rule R m Z (push M) (push H) (push rho)
      (push P) (push Q) q%:R scale t mn rn mr rr Cg gamma J0) ->
  forall w, test a s w ->
    act M H P Q far q%:R K (price t) w <= pow t (-P0)*exp0 (-t)*s^+m.
Proof.
move=> descend big poly bt bottom gn small fn zone mass init carry cheap scalar variation.
have [mn [rn [mr [rr tv0]]]] :=
  @aer_separation_transport_variation R m a s sp M H rho q%:R mm rm mh rh tv
    (ler0n R q).
have [mp0 pr0] := @aer_separation_transport_radon R m a s sp P mp pr.
have [mq0 rq0] := @aer_separation_transport_radon R m a s sp Q mq rq.
have [md0 rd0] := @aer_separation_transport_radon R m a s sp far md rd.
have pos : 0 < scale by rewrite invr_gt0 exprn_gt0.
have unit0 := @aer_separation_unit_mass R m a s sp rho P Q _ mass.
apply: (@aer_separation_unit_action R m a s sp M H P Q far q%:R K (price t)
  mm rm mh rh mp pr mq rq md rd).
exact (descend t b gamma Z _ _ _ _ _ _ q%:R scale f good u mn rn mr rr
  big poly bt bottom gn small pos (ler0n R q) fn tv0 mp0 pr0 mq0 rq0 md0 rd0
  (fun W => sub (G @^-1` W)) carry cheap scalar (variation _ _ _ _ tv0)
  0 zone unit0 init).
Qed.
End SeparationPlanApplication.
