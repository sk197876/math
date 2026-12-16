(** Santilli (2019), proof of Theorem 2.12. The integer Taylor
    field chosen at every point of the domain is measurable by
    Theorem 2.11 and uniqueness. This gives Isakov's input with
    the actual polynomial at each point, including on null sets. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureAlmostEquality AdmissibleDeformationRectifiableRestriction PartialFunctionBasic MeasurableFunctionUP
  MeasurableFunctionBasic MeasurableAlmostModification PolynomialFunctions PolynomialTaylor SymmetricMultiIndices.
From Isakov1987 Require Import ApproximateJet.
From Santilli2019d Require Import ApproximateFunctionDifferentiability ApproximateTaylorTruncation
  ApproximatePolynomialUniqueness CoordinateTaylorJet ApproximateLinearDifferentiability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.

Section ChosenIntegerJet.
Variables (R : realType) (m l : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E := (R_n R m).
Local Notation F := (R_n R l).
Local Notation X := (inner_metric_space (IP m)).
Local Notation Y := (inner_metric_space (IP l)).
Local Notation L := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation degree := (@symmetric_multi_degree m).
Local Notation zero := (symmetric_multi_zero m).
Variables (A : set X) (f : X -> Y) (P : X -> PolynomialFunction E F).
Local Notation mu := (measure_restrict L A).
Local Notation measurable g := (is_measure_measurable_function mu (partial_function_total g)).
Local Notation coord b := (fun x => (santilli_taylor_coordinate (P x) x b : Y)).
Local Notation approximate k alpha x := (@santilli_2_3_approximately_differentiable R m l A f x k alpha).

Theorem santilli_2_12_chosen_integer_jet (r : nat) :
  (0 < m)%N -> (0 < l)%N -> measurable f ->
  (forall x, A x -> approximate r 0 x) ->
  (forall x, A x -> @santilli_2_3_polynomial_candidate R m l A f x r 0 (P x)) ->
  @isakov_1_jet_approximately_differentiable R m l r A (fun b => coord b).
Proof.
move=> m0 l0 measurable_f at_x chosen.
have measure_mu := measure_restrict_is_measure LM A.
have value x : A x -> coord zero x = f x.
  by move=> Ax; rewrite santilli_taylor_value_coordinate ((chosen x Ax).2.1 Ax).
have coords b : (degree b <= r)%N -> measurable (coord b).
  case: r at_x chosen value=> [|r] at_x chosen value br.
  - have degree_zero : degree b = 0%N by apply/eqP; rewrite -leqn0.
    have b_zero : b = zero.
      apply/ffunP=> i; rewrite /zero ffunE.
      have lower : (b i <= degree b)%N := symmetric_multi_entry_bound b i.
      by move: lower; rewrite degree_zero leqn0=> /eqP.
    subst b.
    apply: (@measurable_function_almost_equal R X Y mu measure_mu _ _ measurable_f).
    apply: (measure_almost_equal_total _ _ _).2.
    apply: (measure_almost_everywhere_mono measure_mu _ (measure_restrict_almost_everywhere_set LM A)).
    by move=> x Ax; exact: esym (value x Ax).
  have lower : measure_almost_everywhere_on L A [set x | approximate r 1 x].
    have E0 : (A `\` [set x | approximate r 1 x]) = set0.
      apply/seteqP; split=> x; last by case.
      by move=> [Ax fails]; exfalso; exact: fails (santilli_2_12_approximate_differentiability_truncation (at_x x Ax)).
    by rewrite /measure_almost_everywhere_on E0 (measure_empty LM).
  have [_ [Q [g [Q_valid [Q_meas _]]]]] := @santilli_2_11 R m l A f m0 l0 r lower.
  apply: (@measurable_function_almost_equal R X Y mu measure_mu _ _ (Q_meas b br)).
  apply: (measure_almost_equal_total _ _ _).2.
  change (L (A `\` [set x | santilli_taylor_coordinate (Q x) x b = coord b x]) = 0)%E.
  apply: (measure_null_subset LM _ Q_valid)=> x [Ax fails]; split; first exact: Ax.
  move=> [dense other]; apply: fails.
  change (santilli_taylor_coordinate (Q x) x b = santilli_taylor_coordinate (P x) x b).
  by rewrite (santilli_2_4_polynomial_unique_integer_order m0 dense other (chosen x Ax)).
apply: (@santilli_2_12_isakov_integer_jet R m l r A f P (fun b => coord b) value coords).
have E0 : (A `\` [set x | @santilli_2_3_polynomial_candidate R m l A f x r 0 (P x) /\
    forall b, (degree b <= r)%N -> coord b x = santilli_taylor_coordinate (P x) x b]) = set0.
  apply/seteqP; split=> x; last by case.
  by move=> [Ax fails]; exfalso; apply: fails; split=> //; exact: chosen.
by rewrite /measure_almost_everywhere_on E0 (measure_empty LM).
Qed.

End ChosenIntegerJet.

Section CompatibleIntegerJets.
Variables (R : realType) (m l : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E := (R_n R m).
Local Notation F := (R_n R l).
Local Notation X := (inner_metric_space (IP m)).
Variables (A : set X) (f : E -> F) (a : X) (P : nat -> PolynomialFunction E F).
Local Notation candidate r Q := (@santilli_2_3_polynomial_candidate R m l A f a r 0 Q).
Local Notation coef := (polynomial_taylor_coefficient (K:=R)).

Theorem santilli_2_12_integer_coefficients_consistent :
  (0 < m)%N -> @santilli_2_3_density_zero R m (~` A) a ->
  (forall r, candidate r (P r)) ->
  forall p q i, (i <= p <= q)%N -> coef (P p) i a = coef (P q) i a.
Proof.
move=> m0 dense actual.
have successor r i : (i <= r)%N -> coef (P r) i a = coef (P r.+1) i a.
  move=> ir.
  have [Q [lower equal]] := santilli_2_12_approximate_polynomial_truncation (actual r.+1).
  have Q_is_P := santilli_2_4_polynomial_unique_integer_order m0 dense
    (santilli_2_11_integer_candidate_of_linear lower) (actual r).
  by rewrite -Q_is_P; exact: equal.
move=> p q i /andP[ip pq].
elim: q i ip pq=> [|q IH] i ip pq; first by move: pq; rewrite leqn0=> /eqP ->.
move: pq; rewrite leq_eqVlt=> /orP[/eqP same|less]; first by rewrite same.
have pq' : (p <= q)%N by move: less; rewrite ltnS.
exact: (etrans (IH i ip pq') (successor q i (leq_trans ip pq'))).
Qed.

End CompatibleIntegerJets.
