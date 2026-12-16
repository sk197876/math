(** OpenAI (2026), Lemma 5.1. Integration over the good set. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology lra.
From Federer Require Import RealMetricBackground ExtendedRealOrderTopology PartialFunctionUP
  PartialFunctionBasic PartialFunctionPrecomposition MeasureUP MeasureBasic MeasurePushforward
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasurableFunctionUP SummableRealFunctionUP CharacteristicFunctionUP
  CharacteristicFunctionSealed BVCurveMeasurable BorelFunctionUP BorelFunctionBasic
  MeasurableRealEmbedding.
From mathcomp Require Import normedtype.
From Federer Require Import SummableRealArithmetic MeasureIntegralAlmostEquality
  PushforwardIntegral StieltjesDistributionFunction BoundedSubsetSummability
  MeasurableGraphEquivalence RadonBorelRegularity MeasurableTotalBasic
  BorelRegularMeasureUP RadonMeasureUP MeasureIntegralComparison
  PartialExtendedOrderLoci MeasureSubsetIntegral MeasureDensity MeasureDensityUP
  RealTotalCharacteristicBounds DerivationIntegral RealSubsetIntegralGraph.
From OpenAI2026aer Require Import WeightedImage.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessSheetTest.
Variables (R : realType) (X Y : topologicalType).
Variables (V : set X -> \bar R) (F : X -> Y) (B : set Y).
Local Notation line := (real_line_metric R).
Local Notation int f a := (is_measure_integral V (real_total_integrand f) a%:E).
Local Notation proj w := (measure_pushforward F
  (measure_with_density V (real_total_integrand w))).
Local Notation g := (fun z => @CharacteristicFunction.value R Y B (F z)).
Local Notation laws := (@CharacteristicFunction.laws R Y B).
Hypotheses (mv : is_measure V) (rv : is_radon_measure V)
  (mb : measure_measurable V (F @^-1` B)).

(** Source for [aer_excess_sheet_weight]: blueprint ex:bottom.
    Pull the integral of a projected weight over B
    back to the original bundle. *)
Lemma aer_excess_sheet_weight (w : X -> line) (d : R) :
    (forall x, 0 <= w x) -> continuous w ->
    proj w B = d%:E -> int (fun z => g z*w z) d.
Proof.
move=> wn cw mass.
have mw := aer_borel_real_integrand mv rv (continuous_borel_function cw).
have area := nonnegative_density_subset_integral mv mw
  (real_total_nonnegative_almost mv wn) mb.
change (is_measure_subset_integral V (F @^-1` B) (real_total_integrand w) (proj w B)) in area.
rewrite mass in area.
apply: ((@real_subset_integral_total R X V (F @^-1` B) w (fun z => g z*w z)
  d%:E _ _).1 area).
- by move=> z bz; rewrite (characteristic_on_set laws bz) mul1r.
by move=> z out; rewrite (characteristic_off_set laws out) mul0r.
Qed.

(** Source for [aer_excess_sheet_test]: blueprint ex:bottom.
    The quadratic error is bounded by the upper tilt
    threshold times the tilt itself. *)
Theorem aer_excess_sheet_test (e w : X -> line) (J : X -> R) (K h u v d c : R) :
    (forall x, 0 <= e x) -> continuous e ->
    (forall x, 0 <= w x) -> continuous w ->
    (forall x, 2*(1-J x)-e x <= (e x)^+2 + K*w x) ->
    measure_almost_everywhere V [set x | B (F x) -> e x <= h] ->
    measure_pushforward F V B = u%:E -> proj e B = d%:E -> proj w B = c%:E ->
    int (fun z => g z*J z) v -> 2*(u-v)-d <= h*d+K*c.
Proof.
move=> en ce wn cw jac small mass ie iw ij.
have ie0 := aer_excess_sheet_weight en ce ie.
have iw0 := aer_excess_sheet_weight wn cw iw.
have i0 : int g u.
  rewrite -mass /measure_pushforward.
  have eqn : g = @CharacteristicFunction.value R X (F @^-1` B).
    apply: funext=> z; case: (pselect (B (F z)))=> bz.
    - by rewrite (characteristic_on_set laws bz)
        (characteristic_on_set (@CharacteristicFunction.laws R X (F @^-1` B)) bz).
    by rewrite (characteristic_off_set laws bz)
      (characteristic_off_set (@CharacteristicFunction.laws R X (F @^-1` B)) bz).
  rewrite eqn; exact (aer_characteristic_integral mv mb).
have left := real_total_integral_subtract mv
  (real_total_integral_scale mv 2 (real_total_integral_subtract mv i0 ij)) ie0.
have right := real_total_integral_add mv
  (real_total_integral_scale mv h ie0) (real_total_integral_scale mv K iw0).
rewrite -lee_fin; apply: (measure_integral_monotone mv left right).
apply: (measure_almost_everywhere_mono mv _ small)=> x sx.
exists (2*(g x-g x*J x)-g x*e x)%:E,(h*(g x*e x)+K*(g x*w x))%:E.
rewrite !real_total_integrand_graph lee_fin; split=> //; split=> //.
case: (pselect (B (F x)))=> bx.
- rewrite (characteristic_on_set laws bx) !mul1r.
  apply: (le_trans (jac x)); rewrite lerD2r expr2.
  exact (ler_wpM2r (en _) (sx bx)).
by rewrite (characteristic_off_set laws bx) !mul0r !subr0 !mulr0 addr0.
Qed.
End ExcessSheetTest.
