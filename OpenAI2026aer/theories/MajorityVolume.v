(** OpenAI (2026), Lemma 2.7. The volume used for the
    exceptional proportion is that of the inner ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls RealNormUP NormMetric
  NormDifferentialUP NormClassOneUP NormRegularity HilbertFormCompactness
  FiniteNormEquivalence EuclideanLebesgueDimensions EuclideanBallVolume
  MeasureUP MeasureBasic MeasureIntegralUP MeasureAlmostUP SummableRealFunctionUP
  CompactSupportFunctionUP RadonMeasureUP RadonCompactScalarIntegral.
From CalderonZygmund1952 Require Import CompactPartial.
From OpenAI2026aer Require Import PotentialMeasure PotentialSigned PotentialDensity
  PotentialGradient PotentialWeakSum CountMeasure CountAction CountPotential
  PotentialProfile GradientRow GradientData CountGradient CountVariation CountConclusion ScalarArea ScalarTests CountBall.
From Federer Require Import RealTotalCharacteristicBounds CharacteristicFunctionUP
  CharacteristicFunctionSealed MeasureCharacteristicIntegral EuclideanClosedBallCompact
  RadonBorelRegularity BorelRegularMeasureUP BorelFamilyBasic.
From Federer Require Import RealMetricBackground BorelFunctionUP BorelFunctionBasic
  BorelFiniteRealProduct TopologicalBorel NormClassZeroTopology ScalarSignBorel
  EuclideanDistributionMeasureContext MeasureIntegralUniqueness.

From Federer Require Import RegularMeasureUP.
From OpenAI2026aer Require Import ScalarVolume.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MajorityVolume.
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
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation laws := (@CharacteristicFunction.laws R X).
Variable a : V -> R.
Variable mu : set X -> \bar R.
Hypotheses (mm : is_measure mu) (rm : is_radon_measure mu)
  (reference : aer_scalar_reference a mu).
Local Notation unit := (U (1:R)%R).

(** Source for [aer_majority_volume]: blueprint lt:config,
    eq:st:scaled-volume. Compare the reference volume of
    the unit ball with the Lebesgue volume. *)
Lemma aer_majority_volume (A : R) :
  0 < A -> (forall x, outer x -> A^-1 <= a x <= A) ->
  is_regular_measure mu /\ exists v : R, mu unit = v%:E /\ A^-1*omega <= v.
Proof.
move=> ap density; split.
- exact (borel_regular_is_regular mm (radon_borel_regular mm rm)).
have bi := open_borel_set (@aer_scalar_ball_open R m 1).
have mi := borel_regular_borel_measurable mv bv bi.
have sub : unit `<=` inner by move=> x ux; apply: (lt_trans ux); rewrite ltr1n.
have [v [eq vi]] := aer_scalar_subset_volume mm rm reference bi sub.
have vt : vol unit = omega%:E := (euclidean_unit_ball_volumeE R m).1.
have ip : 0 < A^-1 by rewrite invr_gt0.
exists v; split=> //; rewrite -lee_fin EFinM -vt.
apply: (real_total_integral_level_lower_bound mv mi ip vi).
- move=> x; case: (pselect (unit x))=> ux.
  + rewrite (characteristic_on_set (laws _) ux) mul1r.
    exact (le_trans (ltW ip) (andP (density x (aer_scalar_ball_inclusion (sub x ux)))).1).
  by rewrite (characteristic_off_set (laws _) ux) mul0r.
move=> x ux; rewrite (characteristic_on_set (laws _) ux) mul1r.
exact (andP (density x (aer_scalar_ball_inclusion (sub x ux)))).1.
Qed.
End MajorityVolume.
