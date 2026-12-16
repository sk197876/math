(** OpenAI (2026), Lemma 2.5. Choose the constants before
    the reference chart and the varifold. *)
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
  PotentialProfile GradientRow GradientData CountGradient CountVariation CountConclusion ScalarArea.
From Federer Require Import RealMetricBackground BorelFunctionUP BorelFunctionBasic
  BorelFiniteRealProduct TopologicalBorel NormClassZeroTopology ScalarSignBorel
  EuclideanDistributionMeasureContext MeasureIntegralUniqueness.

From OpenAI2026aer Require Import CountConclusion TotalVariation MassVariation
  CountPropagation ScalarTests.

From OpenAI2026aer Require Import ScalarSelection ScalarCriterion.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScalarLaw.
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

Local Notation line := (real_line_metric R).
Variables (A D J d : R).

(** Source for [aer_scalar_law]: blueprint lt:scalar.
    Allow any real representative which preserves the level
    volumes of the extended count. *)
Definition aer_scalar_law (B t : R) :=
  forall (f : V -> R) (nu mu : set X -> \bar R)
    (mn : is_measure nu) (rn : is_radon_measure nu)
    (mm : is_measure mu) (rm : is_radon_measure mu) (a : V -> R)
    (eps : R) (count : V -> \bar R),
    0 <= eps -> eps <= t ->
    (forall x, ~ outer x -> f x = 0) -> (forall x, exists j : nat, f x = j%:R) ->
    (forall x, outer x -> A^-1 <= a x <= A) ->
    (forall x, outer x -> {for x, continuous (fun y : X => ((a y)^-1 : line))}) ->
    aer_scalar_reference a mu -> aer_scalar_area f nu a (J*eps) ->
    aer_divergence_inequality nu a (D*eps) ->
    (forall (G : set X) (r : nat), G `<=` outer ->
      mu (G `&` [set x | count x <> (r%:R)%:E]) = mu (G `&` [set x | f x <> r%:R])) ->
    (forall r : nat, mu (inner `&` [set x | count x = (r%:R)%:E]) =
      mu (inner `&` [set x | f x = r%:R])) ->
    exists (w : R) (q : nat), aer_ball_selection a mn rn mm rm count A d eps B J w q.

(** Source for [aer_scalar_law_exists]: blueprint lt:scalar and
    eq:lt:scalar-mass. The constants for selection do not depend
    on a particular average used to identify the integer. *)
Lemma aer_scalar_law_exists :
  (0 < m)%N -> 0 < A -> 0 <= D -> 0 <= J -> 0 < d -> d < 1/2 ->
  exists B t : R, [ /\ 0 <= B, 0 < t,
    (forall H L : R, exists u : R, 0 < u /\ u <= t /\
      forall eps, 0 <= eps -> eps <= u -> J*eps*H+B*eps*L <= 1/4) &
    aer_scalar_law B t ].
Proof.
move=> mp ap dn jn dp dh.
have data := @aer_scalar_criterion R m A D J d mp ap dn jn dp dh.
destruct data as [B [t [bn tp extra select]]].
exists B,t; split=> //.
move=> f nu mu mn rn mm rm a eps count en et off ints bounds inv ref area div err level.
have [w [q [vol2 sel]]] := select f nu mu mn rn mm rm a eps en et off ints
  bounds inv ref area div.
exists w,q; exact (aer_ball_selection_intro area ref err level vol2 sel).
Qed.
End ScalarLaw.
