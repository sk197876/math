(** Kolasiński, Lemmas 9.15 and 9.16. Equality of the weights on
    the good fibres identifies the omitted weight on measurable
    tests with the original weight restricted to their complement. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureSplit MeasureRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope classical_set_scope.

Section DecaySheetRemainder.
Variables (R : realType) (X : choiceType) (mu sigma : set X -> \bar R) (G : set X).
Local Notation remainder := (measure_restrict mu (~` G)).

Theorem mk2_9_15_omitted_weight_on_measurable_sets :
  is_measure mu -> is_measure sigma -> measure_measurable mu G -> (mu G < +oo)%E ->
  (forall A, (sigma A <= mu A)%E) -> (forall A, sigma A = sigma (G `&` A)) -> sigma G = mu G ->
  [ /\ is_measure remainder, (forall A, (remainder A <= mu A)%E), remainder G = 0%E &
    forall A, measure_measurable mu A -> mu A = (sigma A+remainder A)%E ].
Proof.
move=> measure_mu measure_sigma measured_G finite_G order supported equal_G.
split.
- exact: measure_restrict_is_measure measure_mu _.
- move=> A; apply: (@measure_mono R X mu measure_mu _ A)=> x; exact: proj2.
- rewrite /measure_restrict.
  have -> : (~` G) `&` G = set0 by apply/seteqP; split=> x // [outside inside]; exact: outside inside.
  exact: measure_empty measure_mu.
move=> A measured_A.
have compared : (mu (G `&` A) + mu (G `\` A) <= sigma (G `&` A) + mu (G `\` A))%E.
  rewrite -(measured_A G) -equal_G.
  apply: le_trans (@measure_split_upper R X sigma measure_sigma G A) _.
  exact: leeD (lexx _) (order _).
have finite_complement : mu (G `\` A) \is a fin_num.
  have smaller : G `\` A `<=` G by move=> x; exact: proj1.
  rewrite (ge0_fin_numE (@measure_nonnegative R X mu measure_mu (G `\` A))).
  exact: le_lt_trans (measure_mono measure_mu smaller) finite_G.
rewrite (leeD2rE _ _ finite_complement) in compared.
have equality : sigma (G `&` A) = mu (G `&` A) by apply/eqP; rewrite eq_le order compared.
rewrite (measured_G A) (supported A) equality /measure_restrict.
by rewrite (setIC A G) (setIC (~` G) A) -setDE.
Qed.

End DecaySheetRemainder.
