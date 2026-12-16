(** Kolasiński, Lemma 9.19, eq:THXg-v. Integrate the countable
    signed sheet actions on the base, using their finite positive
    and negative integrals. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality functions reals ereal topology ring.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralBounds MeasureIntegralUniqueness MeasureIntegralGraphEquivalence MeasureIntegralAlmostEquality
  MeasureUpperIntegralPositivePart ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic
  TotalCountableNonnegativeIntegral SummableRealFunctionUP SummableRealArithmetic
  NumericalSum NumericalSumDifference NumericalSumValues NonnegativeSum NonnegativeSumSupport ExtendedRealPartial.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayFibreSignedIntegral.
Variables (R : realType) (X : choiceType) (J : countType) (mu : set X -> \bar R).
Variables (p n : J -> X -> R) (a b : J -> R) (P N : R) (f : X -> R).
Local Notation sumG G x := (nonnegative_sum setT (fun j => (G j x)%:E)).
Local Notation signed x := (numerical_sum setT (fun j => ((p j x-n j x)%R)%:E)).

Local Lemma finite_parts (G : J -> X -> R) (c : J -> R) (C : R) :
  is_measure mu -> (forall j x, 0 <= G j x) ->
  (forall j, is_measure_integral mu (real_total_integrand (G j)) (c j)%:E) ->
  nonnegative_sum setT (fun j => (c j)%:E) = C%:E ->
  measure_almost_everywhere mu [set x | sumG G x \is a fin_num] /\
  is_measure_integral mu (real_total_integrand (fun x => fine (sumG G x))) C%:E.
Proof.
move=> measure_mu G0 each total.
have each_value j : is_measure_integral mu (partial_function_total (fun x => ((G j x)%:E : extended_real_line R))) (c j)%:E.
  apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ (each j))=> x y.
  exact: real_total_integrand_graph.
have G_positive j x : (0 <= (G j x)%:E)%E by rewrite lee_fin; exact: G0.
have all_values := @total_countable_nonnegative_integral R X J mu measure_mu setT
  (fun j x => (G j x)%:E) (fun j => (c j)%:E) (countableP _)
  (fun j _ => G_positive j) (fun j _ => each_value j).
rewrite total in all_values.
have upper := measure_upper_integral_unique (measure_upper_integral_specification _ _) all_values.2.1.
have finite_upper : (measure_upper_integral mu (partial_function_total (fun x => sumG G x)) < +oo)%E.
  by rewrite upper ltry.
have finite_where := (@measure_finite_upper_integral_consequences R X mu measure_mu _ finite_upper).2.
have finite_almost : measure_almost_everywhere mu [set x | sumG G x \is a fin_num].
  apply: (measure_almost_everywhere_mono measure_mu _ finite_where)=> x [z [value finite_val]].
  change (sumG G x = z) in value.
  change (is_true (sumG G x \is a fin_num)).
  have positive : (0 <= sumG G x)%E := nonnegative_sum_nonnegative _ _.
  by rewrite (ge0_fin_numE positive) value.
split; first exact finite_almost.
apply: (@measure_integral_almost_equal R X mu measure_mu _ _ _ all_values).
apply: (measure_almost_everywhere_mono measure_mu _ finite_almost)=> x finite_x.
exists (sumG G x); split; first by [].
by rewrite real_total_integrand_graph fineK.
Qed.

Theorem mk2_9_19_integral_of_signed_fibre_actions :
  is_measure mu -> (forall j x, 0 <= p j x /\ 0 <= n j x) ->
  (forall j, is_measure_integral mu (real_total_integrand (p j)) (a j)%:E /\
    is_measure_integral mu (real_total_integrand (n j)) (b j)%:E) ->
  nonnegative_sum setT (fun j => (a j)%:E) = P%:E ->
  nonnegative_sum setT (fun j => (b j)%:E) = N%:E ->
  measure_almost_everywhere mu [set x | signed x = Some (f x)%:E] ->
  is_measure_integral mu (real_total_integrand f) (P-N)%:E.
Proof.
move=> measure_mu nonnegative integrals sum_a sum_b fibre.
have [fin_p I_p] := @finite_parts p a P measure_mu (fun j x => (nonnegative j x).1) (fun j => (integrals j).1) sum_a.
have [fin_n I_n] := @finite_parts n b N measure_mu (fun j x => (nonnegative j x).2) (fun j => (integrals j).2) sum_b.
have result := @real_total_integral_subtract R X mu measure_mu _ _ P N I_p I_n.
apply: (@measure_integral_almost_equal R X mu measure_mu _ _ _ result).
have fin_both := measure_almost_everywhere_and measure_mu fin_p fin_n.
apply: (measure_almost_everywhere_mono measure_mu _ (measure_almost_everywhere_and measure_mu fin_both fibre)).
move=> x [[finite_p finite_n] fibre_x].
have terms : (fun j => ((p j x-n j x)%R)%:E) = fun j => ((p j x)%:E-(n j x)%:E)%E.
  by apply: funext=> j; rewrite EFinB.
have pos_p j : (0 <= (p j x)%:E)%E by rewrite lee_fin; exact: (nonnegative j x).1.
have pos_n j : (0 <= (n j x)%:E)%E by rewrite lee_fin; exact: (nonnegative j x).2.
have finite_sum : ((sumG p x < +oo) || (sumG n x < +oo))%E.
  by rewrite -(fineK finite_p) ltry.
have evaluated := @numerical_sum_difference R J setT (fun j => (p j x)%:E) (fun j => (n j x)%:E)
  (fun j _ => pos_p j) (fun j _ => pos_n j) finite_sum.
change (signed x = Some (f x)%:E) in fibre_x.
rewrite terms evaluated -(fineK finite_p) -(fineK finite_n) /extended_subtract /extended_add /= in fibre_x.
exists (f x)%:E; split; last by rewrite real_total_integrand_graph.
apply/real_total_integrand_graph.
change ((fine (sumG p x)-fine (sumG n x))%:E = (f x)%:E).
injection fibre_x=> equal.
by first [exact: equal | rewrite equal | rewrite -equal].
Qed.

End DecayFibreSignedIntegral.
