(** OpenAI (2026), Lemma 2.3(4), blueprint lt:jacobian.
    Real integrals on sets of finite measure. *)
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
  BorelRegularMeasureUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RealIntegrals.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypothesis hm : is_measure mu.
Local Notation line := (real_line_metric R).
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

(** Source for [aer_bounded_supported]: blueprint lt:jacobian,
    item:lt:jac:compare. Apply Federer (1969), 2.4.4(5), p. 82,
    to the characteristic function of the support set. *)
Lemma aer_bounded_supported (f : X -> R) (B : set X) (C : R) :
  measure_measurable mu B -> (mu B < +oo)%E -> 0 <= C ->
  is_measure_measurable_function mu (partial_function_total (f : X -> line)) ->
  (forall x, B x -> `|f x| <= C) -> (forall x, ~ B x -> f x = 0) ->
  summable_real_functions mu f.
Proof.
move=> mb finite c0 mf bound off.
have realf : is_measure_measurable_function mu (real_total_integrand f).
  apply: (measurable_function_graph_equivalent _ (measurable_total_real_embedding hm mf)).
  by move=> x y; rewrite real_total_integrand_graph.
have law := @CharacteristicFunction.laws R X B.
apply: (@bounded_supported_partial_summable R X mu _ B _ C hm mb finite law c0 realf).
apply: (measure_almost_everywhere_mono hm _ (measure_almost_everywhere_true hm))=> x _.
exists (f x); split; first by apply/real_total_integrand_graph.
case: (pselect (B x))=> bx.
- by rewrite (characteristic_on_set law bx) mulr1; exact: bound.
by rewrite (characteristic_off_set law bx) mulr0 (off _ bx) normr0.
Qed.

(** Source for [aer_real_pushforward]: Federer (1969), 2.4.18(1),
    p. 90, used in blueprint lt:jacobian, item:lt:jac:compare. *)
Lemma aer_real_pushforward (Y : choiceType) (p : X -> Y) (g : Y -> R) a :
  int (fun x => g (p x)) a ->
  is_measure_integral (measure_pushforward p mu) (real_total_integrand g) a%:E.
Proof.
move=> source.
have hi : is_measure_integral mu (partial_function_precompose p (real_total_integrand g)) a%:E.
  apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ source)=> x t.
  change (partial_function_graph (real_total_integrand (fun y => g (p y))) x t <->
    partial_function_graph (real_total_integrand g) (p x) t).
  by rewrite !real_total_integrand_graph.
exact: ((@measure_pushforward_integral_iff R X Y mu hm p _ hi.1 _).1 hi).
Qed.

(** Source for [aer_real_integral_bound]: blueprint lt:jacobian,
    item:lt:jac:compare. Compare both signs of the integrand with
    a common majorant. *)
Lemma aer_real_integral_bound (f g : X -> R) a b C :
  int f a -> int g b -> (forall x, `|f x| <= C * g x) -> `|a| <= C*b.
Proof.
move=> fi gi high.
have up := @real_total_integral_scale R X mu hm g b C gi.
have low := @real_total_integral_scale R X mu hm f a (-1) fi.
rewrite ler_norml; apply/andP; split.
- rewrite -lerNl -mulN1r.
  apply: (real_total_integral_le hm low up)=> x.
  have hx := high x.
  by rewrite mulN1r lerNl; rewrite ler_norml in hx; exact: (andP hx).1.
apply: (real_total_integral_le hm fi up)=> x; have hx := high x.
by rewrite ler_norml in hx; exact: (andP hx).2.
Qed.
(** Source for [aer_real_integral_discrepancy]: blueprint
    lt:jacobian, item:lt:jac:compare, penultimate display. *)
Lemma aer_real_integral_discrepancy (f j w : X -> R) a b d C :
  int f a -> int (fun x => f x * j x) b -> int (fun x => `|f x| * w x) d ->
  (forall x, `|j x - 1| <= C * w x) -> `|a-b| <= C*d.
Proof.
move=> fi ji wi high.
apply: (aer_real_integral_bound (real_total_integral_subtract hm fi ji) wi)=> x.
rewrite -{1}(mulr1 (f x)) -mulrBr normrM distrC mulrCA.
exact: (ler_wpM2l (normr_ge0 _) (high x)).
Qed.

(** Source for [aer_finite_density_integral]: blueprint
    lt:jacobian, item:lt:jac:compare. Replace a density that is
    finite almost everywhere by its real part. *)
Lemma aer_finite_density_integral (g : X -> R) (w : X -> \bar R) a :
  measure_almost_everywhere mu [set x | w x \is a fin_num] ->
  is_measure_integral mu (partial_function_total
    (fun x => ((g x)%:E * w x : extended_real_line R)%E)) a%:E ->
  int (fun x => g x * fine (w x)) a.
Proof.
move=> ae gi; apply: (measure_integral_almost_equal hm gi).
apply: (measure_almost_everywhere_mono hm _ ae)=> x fx.
exists ((g x)%:E * w x)%E; split=> //.
by rewrite real_total_integrand_graph EFinM (fineK fx).
Qed.
End RealIntegrals.
