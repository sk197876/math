(** Kolasiński, Lemma 9.22, equations (ip:tilt) and (ks-est).
    The square integral of the ordinary differential on the good
    base is also the square integral of the selected weak gradient. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  RestrictedAlmostEverywhere FiniteBorelProductRestriction MeasureIntegralUP MeasureSubsetIntegral
  RestrictedIntegralIdentity MeasureIntegralAlmostEquality SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayMatchingGradientTransfer.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Variables (U E : set X) (weak actual : X -> R).
Local Notation u := (measure_restrict mu U).
Local Notation e := (measure_restrict mu E).
Local Notation squared g := (real_total_integrand (fun x => (g x)^+2)).

Theorem mk2_9_22_matching_gradient_transfer (a : R) :
  is_measure mu -> measure_measurable mu E -> E `<=` U ->
  measure_almost_everywhere u [set x | weak x=actual x /\ weak x <= 2] ->
  is_measure_subset_integral mu E (squared actual) a%:E ->
  is_measure_subset_integral mu E (squared weak) a%:E /\
  measure_almost_everywhere_on mu (U `\` E) [set x | weak x <= 2].
Proof.
move=> measure_mu measured_E EU gradient integral_E.
have measure_u := measure_restrict_is_measure measure_mu U.
have measure_e := measure_restrict_is_measure measure_mu E.
have on_E := @almost_everywhere_for_restricted_measure R X u measure_u E _ gradient.
rewrite (measure_restrict_nested_subset mu EU) in on_E.
split.
- have integral := (@restricted_integral_zero_extension_iff R X mu measure_mu E _ _ measured_E).2 integral_E.
  apply: (@restricted_integral_zero_extension_iff R X mu measure_mu E _ _ measured_E).1.
  apply: (measure_integral_almost_equal measure_e integral).
  apply: (measure_almost_everywhere_mono measure_e _ on_E)=> x [equal _].
  exists ((actual x)^+2)%:E; by rewrite !real_total_integrand_graph equal.
have on_U := (restricted_almost_everywhere_iff mu U _).1 gradient.
apply: (@measure_almost_everywhere_on_implication R X mu (U `\` E) _).2.
apply: (measure_almost_everywhere_mono measure_mu _ on_U)=> x at_x [Ux _].
exact: (at_x Ux).2.
Qed.

End DecayMatchingGradientTransfer.
