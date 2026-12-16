(** OpenAI (2026), Lemma 2.5. Pass from the projected
    mass divided by the volume factor to the integer count. *)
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
  PotentialProfile GradientRow GradientData.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CountGradient.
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
Hypotheses (sf : sm f) (fn : forall x, 0 <= f x).

Variable nu : set X -> \bar R.
Variable a : V -> R.
Local Notation quotient p z :=
  (is_measure_integral nu (real_total_integrand (fun x => p x / a x)) z%:E).
Local Notation v := (aer_count_action sf fn).
Local Notation act := (@aer_act R m).

(** Source for [aer_divergence_inequality]: blueprint lt:scalar
    and lt:new-chart-volume. The integral is that of the
    divergence of the divided coordinate field. *)
Definition aer_divergence_inequality (D : R) :=
  forall (i : 'I_m) (p : V -> R) (u : 'I_m -> V -> R) (s H : R),
    s < 4 -> aer_bounded_test p u s H ->
    exists z : R, quotient (u i) z /\ `|z| <= D*H.

(** Source for [aer_count_division]: blueprint lt:jacobian
    and lt:scalar. Compare the integral of a divided test
    with the integral of the test against the count. *)
Definition aer_count_division (J : R) :=
  forall (p : V -> R) (s H z w : R), s < 4 -> cont p -> cz_supported s p ->
    (forall x, `|p x| <= H) -> quotient p z -> int (fun x => p x * f x) w ->
    `|z-w| <= J*H.

(** Source for [aer_count_gradient_inequality]: blueprint lt:scalar.
    Use a partial derivative itself as the test in the area
    comparison. No second derivative enters the bound. *)
Lemma aer_count_gradient_inequality (D J : R) :
  aer_divergence_inequality D -> aer_count_division J ->
  aer_gradient_inequality v (D+J).
Proof.
move=> bd area i p u s H s4 test.
have [z [zi high]] := bd i p u s H s4 test.
have ci := norm_class_continuous (aer_partial_smooth test i 0%N).
have oi := aer_partial_supported test i.
have wi := aer_count_action_integral sf fn ci oi.
have cmp := area (u i) s H z _ s4 ci oi (aer_partial_bound test i) zi wi.
have diff := ler_normB z (z-act v (u i)).
by rewrite opprB addrCA subrr addr0 in diff; rewrite mulrDl; exact (le_trans diff (lerD high cmp)).
Qed.

(** Source for [aer_count_gradient_data]: blueprint eq:lt:gradient-equation.
    The area error enters the bound before the representation.
    Thus the measure to which Lemma 2.4 applies is the count
    times Lebesgue measure. *)
Theorem aer_count_gradient_data (D J eps : R) :
  0 <= D -> 0 <= J -> 0 <= eps ->
  aer_divergence_inequality (D*eps) -> aer_count_division (J*eps) ->
  exists (F : 'I_m -> 'I_m -> signed) (g : 'I_m -> signed),
    aer_gradient_equation v F g /\
    aer_gradient_cost F g <= @aer_gradient_factor R m * (D+J) * eps.
Proof.
move=> dn jn en bd area.
have grad := aer_count_gradient_inequality bd area.
rewrite -mulrA mulrDl.
exact (aer_gradient_data (addr_ge0 (mulr_ge0 dn en) (mulr_ge0 jn en)) grad).
Qed.
End CountGradient.
