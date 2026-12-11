(** Allard (1972), 2.6(1), printed p. 424; blueprint labels al:2.6(1)
    and rem:2.6(1). Allard's Borel regular measures keep nonnegative values,
    countable additivity over disjoint Borel sequences with an arbitrary test
    set, and the infimum over Borel supersets. The infimum is expressed by
    Federer's characteristic predicate [is_borel_regularisation mu mu]. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology.
From Federer Require Import NonnegativeSum NonnegativeSumSupport NonnegativeSumRestriction
  NonnegativeSumNatPrefix MeasureUP TopologicalBorel BorelRegularisationUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section AllardBorelRegularMeasure.
Variable R : realType.
Variable X : topologicalType.
Implicit Types mu : set X -> \bar R.

(** Source for [is_allard_borel_regular_measure]: Allard 2.6(1), p. 424:
    "We say mu is a Borel regular measure on X if mu is a nonnegative
    extended real valued function on the set of subsets of X such that"
    mu is countably additive on disjoint Borel sequences and
    mu(A) = inf {mu(B) : A subset B, B Borel}. The vanishing at the empty set
    follows from nonnegativity and additivity and is retained explicitly;
    rem:2.6(1) explains why it is necessary. Definition. *)
Record is_allard_borel_regular_measure mu : Prop := {
  (** Source for [allard_measure_nonnegative]: Allard 2.6(1), p. 424:
      nonnegative extended real values. *)
  allard_measure_nonnegative : forall A, 0 <= mu A;
  (** Source for [allard_measure_empty]: Allard 2.6(1), p. 424: the
      consequence mu(empty) = 0 of the displayed additivity. *)
  allard_measure_empty : mu set0 = 0;
  (** Source for [allard_measure_disjoint_borel]: Allard 2.6(1), p. 424,
      the displayed additivity for a disjointed sequence of Borel sets and
      every subset A of X. *)
  allard_measure_disjoint_borel : forall (A : set X) (B : nat -> set X),
    (forall i, borel_set (B i)) ->
    (forall i j, i != j -> forall x, B i x -> B j x -> False) ->
    mu (A `&` \bigcup_i B i) =
      nonnegative_sum setT (fun i => mu (A `&` B i));
  (** Source for [allard_measure_borel_infimum]: Allard 2.6(1), p. 424:
      mu(A) is the greatest lower bound of the values on Borel supersets. *)
  allard_measure_borel_infimum : is_borel_regularisation mu mu
}.

End AllardBorelRegularMeasure.

(** Source for [nonnegative_sum_two_initial]: supporting computation for
    rem:2.6(1): a nonnegative sequence supported on the indices zero and one
    has sum equal to its first two terms. This is set theory and Federer
    2.1.1(9), not an additional measure hypothesis. *)
Lemma nonnegative_sum_two_initial (R : realType) (f : nat -> \bar R) :
  (forall n, 0 <= f n) -> (forall n, (2 <= n)%N -> f n = 0) ->
  nonnegative_sum setT f = f 0%N + f 1%N.
Proof.
move=> hnon hzero.
rewrite (@nonnegative_sum_split R nat setT [set k | (k < 2)%N] f
  (fun n _ => hnon n)).
have htail : nonnegative_sum (setT `\` [set k | (k < 2)%N]) f = 0.
  apply: nonnegative_sum_zero=> n [_ hn].
  by apply: hzero; case: ltnP hn.
rewrite htail adde0 setTI.
rewrite (nonnegative_sum_nat_prefix_succ 1%N hnon).
rewrite (nonnegative_sum_nat_prefix_succ 0%N hnon).
by rewrite nonnegative_sum_nat_prefix_zero add0e.
Qed.

Section BorelBooleanAdditivity.
Variable R : realType.
Variable X : topologicalType.
Variable mu : set X -> \bar R.
Hypothesis hmu : is_allard_borel_regular_measure mu.

(** Source for [allard_borel_disjoint_union]: Allard 2.6(1), p. 424, the
    two-set case of additivity needed in rem:2.6(1). *)
Lemma allard_borel_disjoint_union (A B C : set X) :
  borel_set B -> borel_set C -> (forall x, B x -> C x -> False) ->
  mu (A `&` (B `|` C)) = mu (A `&` B) + mu (A `&` C).
Proof.
move=> hB hC hd.
pose D n := match n with 0 => B | 1 => C | _ => set0 end.
have hD n : borel_set (D n).
  case: n=> [|n]; first exact: hB.
  case: n=> [|n]; first exact: hC.
  by rewrite /D; exact: open_borel_set open0.
have hdis i j : i != j -> forall x, D i x -> D j x -> False.
  case: i=>[|[|i]]; case: j=>[|[|j]]; rewrite /D=> hne x hi hj //.
  - exact: hd hi hj.
  - exact: hd hj hi.
have hu : \bigcup_i D i = B `|` C.
  apply/seteqP; split.
  - move=> x [i _ hx]; case: i hx=> [|[]]//=; [by left|by right].
  - move=> x [hx|hx]; [exists 0%N|exists 1%N]=> //.
have hz n : mu (A `&` D (n.+2)) = 0.
  by rewrite /D /= setI0; exact: (allard_measure_empty hmu).
have he := allard_measure_disjoint_borel hmu A hD hdis.
have hn n : 0 <= mu (A `&` D n) := allard_measure_nonnegative hmu _.
have hz' n : (2 <= n)%N -> mu (A `&` D n) = 0.
  move=> hge; by rewrite -{1}[n](subnKC hge); exact: hz (n.-2).
have hs := @nonnegative_sum_two_initial R (fun n => mu (A `&` D n)) hn hz'.
by rewrite hu hs /D in he.
Qed.

(** Source for [allard_borel_mono]: rem:2.6(1), p. 424: monotonicity on
    Borel sets follows by taking A = B', B_1 = B and
    B_2 = B' \ B in Allard's additivity. *)
Lemma allard_borel_mono (B C : set X) :
  borel_set B -> borel_set C -> B `<=` C -> mu B <= mu C.
Proof.
move=> hB hC hBC.
have hCB : borel_set (C `\` B) := borel_set_difference hC hB.
have hd : B `|` (C `\` B) = C.
  apply/seteqP; split.
  - by move=> x [h|h]; first exact: hBC; exact: h.1.
  - move=> x hx; case: (pselect (B x))=> hb; [by left|right; by split].
have he := allard_borel_disjoint_union setT hB hCB
  (fun x hxB hxCB => hxCB.2 hxB).
rewrite !setTI hd in he; rewrite he.
exact: leeDl (allard_measure_nonnegative hmu (C `\` B)).
Qed.

End BorelBooleanAdditivity.
