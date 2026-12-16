(** OpenAI (2026), Lemma 2.7. From weak estimates for
    one-sided tests to a common interval for one rank. *)
From mathcomp Require Import all_boot all_order all_algebra all_fingroup
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic RegularMeasureContinuity
  ExtendedRealLimitBounds RegularMeasureUP MeasureSplit MeasureAlmostUP MeasureAlmostBasic.
From OpenAI2026aer Require Import SuperlevelLimit.
From OpenAI2026aer Require Import ScalarOrder OrderInterval.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RankConcentration.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypotheses (mm : is_measure mu) (rm : is_regular_measure mu).
Variable U : set X.
Variable Q : nat.
Local Notation lineQ := ('I_Q -> R)%type.
Variables (a : X -> lineQ) (b w : R).
Local Notation test f x := (\sum_j f (a x j)).
Local Notation bad f c := (U `&` [set x | 1/4 < `|test f x-c|]).

(** Source for [aer_rank_tests]: blueprint lt:config,
    eq:lt:multiplier-oscillation. The centre of the weak
    estimate may depend on the chosen half-line. *)
Definition aer_rank_tests :=
  forall t h : R, 0 < h -> exists (f : R -> R) (c : R),
    aer_halfline f t (w+h) /\ (mu (bad f c) <= b%:E)%E.

Hypothesis tests : aer_rank_tests.
Variable u : X -> lineQ.
Hypothesis sorted : forall x, aer_ordered_list (a x) (u x).
Variable j : 'I_Q.
Local Notation r x := (u x j).
Local Notation below t := (U `&` [set x | r x <= t]).
Local Notation above t := (U `&` [set x | t <= r x]).

(** Source for [aer_rank_dichotomy]: blueprint lt:config.
    For any test at least one of the tails consists entirely
    of exceptional fibres. *)
Lemma aer_rank_dichotomy (t h : R) : 0 < h ->
  (mu (below t) <= b%:E)%E \/ (mu (above (t+(w+h))%R) <= b%:E)%E.
Proof.
move=> hp; have [f [c [line bd]]] := @tests t h hp.
case: (pselect (below t `<=` bad f c))=> sub.
- left; exact (le_trans (measure_mono mm sub) bd).
right; apply: (le_trans _ bd); apply: (measure_mono mm)=> y [uy high].
split=> //; rewrite /= ltNge; apply/negP=> cy.
apply: sub=> x [ux low]; split=> //; rewrite /= ltNge; apply/negP=> cx.
have gap := aer_order_gap (j:=j) (sorted x) (sorted y) line low high.
move: cx cy; rewrite !ler_norml=> /andP [_ xc] /andP [yc _].
by lra.
Qed.

(** Source for [aer_rank_concentration]: blueprint lt:config.
    One interval works for the rank outside two small tails. *)
Lemma aer_rank_concentration :
  (b%:E < mu U)%E ->
  exists c : R, (mu (U `&` [set x | ~ (c <= r x <= c+w)%R]) <= (2*b)%:E)%E.
Proof.
move=> large; exact (aer_order_interval mm rm large aer_rank_dichotomy).
Qed.
End RankConcentration.
