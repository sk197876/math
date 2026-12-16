(** Menne (2010), proof of Lemma 3.12(1), pp. 386–387.
    The centre densities are positive integers with sum Q.
    Consequently there are at most Q centres, all in the
    support, and the sum of their lower densities is also Q. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets cardinality
  reals ereal topology.
From Federer Require Import MetricDensities PartialFunctionUP MeasureUP MeasureSupport
  NonnegativeSum NonnegativeSumSupport NonnegativeSumCountable.
From Menne2010 Require Import MultilayerCentreSelection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerHeightCentres.
Variables (R : realType) (X : metricType R) (n Q : nat).
Variables (mu : set X -> \bar R) (Xs : set X).

Theorem menne_3_12_integral_density_centres :
  is_measure mu -> (exists x, Xs x) ->
  (forall x, Xs x -> exists j : nat,
    (0 < j)%N /\ partial_function_graph (metric_density n mu) x (j%:R)%:E) ->
  nonnegative_sum Xs (upper_metric_density n mu) = (Q%:R)%:E ->
  exists F : {fset X}, [ /\ Xs = [set` F], F != fset0, (#|`F| <= Q)%N,
    (forall x, x \in F -> measure_support mu x) &
    nonnegative_sum [set` F] (lower_metric_density n mu) = (Q%:R)%:E ].
Proof.
move=> measure_mu [a Xa] density sum.
have at_least_one x : Xs x -> ((1:R)%:E <= upper_metric_density n mu x)%E.
  move=> Xx; have [j [j0 /metric_density_graph [upper _]]] := density x Xx.
  by rewrite upper lee_fin ler1n.
have same : Xs = Xs `&` [set x | ((1:R)%:E <= upper_metric_density n mu x)%E].
  by apply/seteqP; split=> x; [move=> Xx; split; [exact: Xx | exact: at_least_one] | move=> []].
have finite_Xs : finite_set Xs.
  rewrite {1}same; apply: (@nonnegative_sum_threshold_finite R X Xs (upper_metric_density n mu) 1 ltr01).
  by rewrite sum ltry.
have /finite_fsetP [F equal] := finite_Xs.
have from_F x : x \in F -> Xs x by rewrite equal.
have nonempty : F != fset0 by apply/fset0Pn; exists a; move: Xa; rewrite equal.
have cardinal : (#|`F| <= Q)%N.
  have compare := @nonnegative_finite_threshold_bound R X Xs (upper_metric_density n mu) F 1
    (fun x Fx => conj (from_F x Fx) (at_least_one x (from_F x Fx))).
  by move: compare; rewrite mulr1 sum lee_fin ler_nat.
have same_density x : Xs x -> lower_metric_density n mu x = upper_metric_density n mu x.
  by move=> Xx; have [j [_ /metric_density_graph [upper lower]]] := density x Xx; rewrite upper lower.
have supported x : x \in F -> measure_support mu x.
  move=> Fx; have Xx := from_F x Fx; apply: contrapT=> absent.
  have zero := @menne_lower_density_outside_support R X n mu x measure_mu absent.
  by move: (at_least_one x Xx); rewrite -same_density // zero lee_fin leNgt ltr01.
exists F; split=> //.
rewrite -equal (nonnegative_sum_ext same_density).
exact: sum.
Qed.

End MultilayerHeightCentres.
