(** OpenAI (2026), Lemma 2.5. Selection on a chart from
    the area formula and the first variation bound. *)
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
  PotentialProfile GradientRow GradientData CountGradient CountVariation CountConclusion ScalarArea ScalarTests CountBall ScalarVolume ScalarReciprocal CountUnitBall.
From Federer Require Import MeasureAlmostBasic.
From Federer Require Import BorelContinuousRegion.
From Federer Require Import RealTotalCharacteristicBounds CharacteristicFunctionUP
  CharacteristicFunctionSealed MeasureCharacteristicIntegral EuclideanClosedBallCompact
  RadonBorelRegularity BorelRegularMeasureUP.
From Federer Require Import RealMetricBackground BorelFunctionUP BorelFunctionBasic
  BorelFiniteRealProduct TopologicalBorel NormClassZeroTopology ScalarSignBorel
  EuclideanDistributionMeasureContext MeasureIntegralUniqueness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScalarCriterion.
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

(** Source for [aer_scalar_criterion]: blueprint lt:scalar.
    A bounds the density and its reciprocal. The two errors
    in the geometric estimates have coefficients D and J.
    Choose both thresholds independently of the measures. *)
Theorem aer_scalar_criterion (A D J d : R) :
  (0 < m)%N -> 0 < A -> 0 <= D -> 0 <= J -> 0 < d -> d < 1/2 ->
  exists B t : R, [ /\ 0 <= B, 0 < t,
    (forall H L : R, exists u : R, 0 < u /\ u <= t /\
      forall eps, 0 <= eps -> eps <= u -> J*eps*H + B*eps*L <= 1/4) &
    forall (f : V -> R) (nu mu : set X -> \bar R)
      (mn : is_measure nu) (rn : is_radon_measure nu)
      (mm : is_measure mu) (rm : is_radon_measure mu) (a : V -> R) (eps : R),
      0 <= eps -> eps <= t ->
      (forall x, ~ outer x -> f x = 0) -> (forall x, exists j : nat, f x = j%:R) ->
      (forall x, outer x -> A^-1 <= a x <= A) ->
      (forall x, outer x -> {for x, continuous (fun y : X => ((a y)^-1 : line))}) ->
      aer_scalar_reference a mu -> aer_scalar_area f nu a (J*eps) ->
      aer_divergence_inequality nu a (D*eps) ->
      exists (w : R) (q : nat), mu inner = w%:E /\
        aer_scalar_conclusion f mn rn mm rm d w A (B*eps) (J*eps) q ].
Proof.
move=> mp ap dn jn dp dh.
have ip : 0 < A^-1 by rewrite invr_gt0.
have wp : 0 < A^-1*W := mulr_gt0 ip (mulr_gt0 (euclidean_unit_ball_volumeE R m).2
  (exprn_gt0 m (ltr0n R 2))).
have gn := mulr_ge0 (@aer_gradient_factor_nonnegative R m)
  (addr_ge0 dn (mulr_ge0 jn (ltW ap))).
have main := aer_scalar_unit J mp (ltW ap) gn wp dp dh.
destruct main as [B [t [bn tp extra select]]].
exists B,t; split=> //.
- move=> H L; have [u [up [ut small]]] := extra L (J*H).
  exists u; split=> //; split=> // eps en eu.
  by rewrite mulrAC; exact (small eps en eu).
move=> f nu mu mn rn mm rm a eps en et fo ints density recip reference area div.
have fn x : 0 <= f x by have [j ->] := ints x; exact (ler0n R j).
have eqn := aer_scalar_outer_data ap density recip dn jn en fo fn div area.
destruct eqn as [sf [pos [F [g [eq cost]]]]].
have low x (ux : inner x) := (andP (density x (aer_scalar_ball_inclusion ux))).1.
have high x (ux : inner x) := (andP (density x (aer_scalar_ball_inclusion ux))).2.
have [w [volume le]] := aer_scalar_lower_volume mm rm reference ip low.
have ub := @aer_scalar_upper_volume R m a mu mm rm reference A ap high.
have ab x (ux : U 1 x) : `|a x| <= A.
  have nx : inner x by apply: (lt_trans ux); rewrite ltr1n.
  by rewrite (gtr0_norm (lt_le_trans ip (low x nx))); exact (high x nx).
have natural : measure_almost_everywhere vol
    [set x | inner x -> exists j : nat, f x = j%:R].
  by apply: (measure_almost_everywhere_mono mv _ (measure_almost_everywhere_true mv))=> x _ _;
    exact (ints x).
have cmp := aer_scalar_comparison mn rn mm rm area reference.
have [q sel] := select f sf pos nu mu mn rn mm rm a F g eps w
  en et volume le natural ab ub cmp eq cost.
by exists w,q.
Qed.
End ScalarCriterion.
