(** OpenAI (2026), Lemma 2.5. Bound the changes of
    volume and of the cost of the gradient equation. *)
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
  PotentialProfile GradientRow GradientData CountGradient CountVariation CountConclusion ScalarArea ScalarTests CountBall ScalarVolume.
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

Section ScalarReciprocal.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation V := (R_n R m).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation int f b := (is_measure_integral vol (real_total_integrand f) b%:E).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation cont f := (@norm_class_zero R V R^o N abs (fun _ => True) f).

Local Notation valL := (@aer_integral_value R m vol).
Local Notation signed := (aer_signed_measure R m).
Local Notation sm f := (summable_real_functions vol f).
Variable f : V -> R.

Variable nu : set X -> \bar R.
Variable a : V -> R.
Local Notation quotient p z :=
  (is_measure_integral nu (real_total_integrand (fun x => p x / a x)) z%:E).

Local Notation line := (real_line_metric R).
Local Notation bor g := (is_borel_function (g : X -> line)).
Local Notation U b := [set x : X | N x < b].
Local Notation intm mu g z := (is_measure_integral mu (real_total_integrand g) z%:E).
Local Notation outer := (U (4:R)%R).
Local Notation off g := (forall x, ~ outer x -> g x = 0).
Variable A : R.
Hypotheses (ap : 0 < A) (density : forall x, outer x -> A^-1 <= a x <= A)
  (recip : forall x, outer x -> {for x, continuous (fun y : X => ((a y)^-1 : line))}).

(** Source for [aer_scalar_positive]: blueprint lt:new-chart-volume. *)
Lemma aer_scalar_positive x : outer x -> 0 < a x.
Proof.
move=> ux; apply: (lt_le_trans _ (andP (@density x ux)).1).
by rewrite invr_gt0.
Qed.

(** Source for [aer_scalar_reciprocal]: blueprint lt:new-chart-volume.
    Extend the reciprocal by zero outside the open ball. *)
Lemma aer_scalar_reciprocal :
  exists r : V -> R, [ /\ bor r, off r, forall x, `|r x| <= A &
    forall x, outer x -> r x = (a x)^-1 ].
Proof.
pose r x := if pselect (outer x) then (a x)^-1 else 0.
have bo := open_borel_set (@aer_scalar_ball_open R m 4).
exists r; split.
- exact (@borel_continuous_region_extension X line outer _ 0 bo recip).
- by move=> x out; rewrite /r; case: pselect.
- move=> x; rewrite /r; case: pselect=> ux; last by rewrite normr0 ltW.
  have ax := aer_scalar_positive ux.
  have an : 0 < A^-1 by rewrite invr_gt0.
  have bound : (a x)^-1 <= A^-1^-1 by rewrite (lef_pV2 ax an); exact (andP (@density x ux)).1.
  by rewrite invrK in bound; rewrite normfV (gtr0_norm ax).
by move=> x ux; rewrite /r; case: pselect.
Qed.

(** Source for [aer_scalar_outer_data]: blueprint eq:lt:count-area
    and eq:lt:gradient-equation. The factor A enters only
    the contribution from the area comparison. *)
Theorem aer_scalar_outer_data (D J eps : R) :
  0 <= D -> 0 <= J -> 0 <= eps -> off f -> (forall x, 0 <= f x) ->
  aer_divergence_inequality nu a (D*eps) -> aer_scalar_area f nu a (J*eps) ->
  exists (sf : sm f) (fn : forall x, 0 <= f x)
    (F : 'I_m -> 'I_m -> signed) (g : 'I_m -> signed),
    aer_gradient_equation (aer_count_action sf fn) F g /\
    aer_gradient_cost F g <= @aer_gradient_factor R m * (D+J*A) * eps.
Proof.
move=> dn jn en fo fn bd area.
have [r [br ro rb inv]] := aer_scalar_reciprocal.
have sf := aer_scalar_summable area br (ltW ap) rb ro inv aer_scalar_positive fo.
have cmp : aer_count_division f nu a (J*A*eps).
  rewrite mulrAC.
  exact (aer_scalar_division area br (ltW ap) rb inv aer_scalar_positive).
exists sf,fn.
exact (aer_count_gradient_data sf fn dn (mulr_ge0 jn (ltW ap)) en bd cmp).
Qed.
End ScalarReciprocal.
