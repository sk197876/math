(** OpenAI (2026), Lemma 2.7. Impose one condition for each
    rank. Two remaining fibres match in the scalar projection. *)
From mathcomp Require Import all_boot all_order all_algebra all_fingroup
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic RegularMeasureContinuity
  ExtendedRealLimitBounds RegularMeasureUP MeasureSplit MeasureAlmostUP MeasureAlmostBasic.
From OpenAI2026aer Require Import SuperlevelLimit.
From OpenAI2026aer Require Import ScalarOrder OrderInterval.
From Federer Require Import MeasureFiniteUnionBound.
From OpenAI2026aer Require Import RankConcentration.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OrderedFibres.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypotheses (mm : is_measure mu) (rm : is_regular_measure mu).
Variable U : set X.
Variable Q : nat.
Local Notation lineQ := ('I_Q -> R)%type.
Variables (a : X -> lineQ) (b w : R).

(** Source for [aer_rank_union]: blueprint lt:config.
    Count the exceptional volume once for each test. *)
Lemma aer_rank_union (d : nat) (B : 'I_d -> set X) (p : R) :
  (forall j, (mu (B j) <= p%:E)%E) ->
  (mu (\bigcup_j B j) <= (d%:R * p)%:E)%E.
Proof.
move=> bd; apply: (le_trans (measure_finite_union_bound B mm)).
have eq : d%:R * p = \sum_(i < d) p by rewrite sumr_const card_ord mulr_natl.
rewrite eq -sumEFin; by apply: lee_sum=> j _.
Qed.

(** Source for [aer_ordered_fibres]: blueprint lt:config,
    comparison of the two empirical distributions. The
    exceptional set depends only on the tests and the rank
    intervals. The permutation may depend on the pair. *)
Theorem aer_ordered_fibres :
  (b%:E < mu U)%E -> aer_rank_tests mu U a b w ->
  exists B : set X, (mu B <= (Q%:R*(2*b))%:E)%E /\
    forall x y, U x -> U y -> ~ B x -> ~ B y ->
    exists p : 'S_Q, forall j, `|a x j-a y (p j)| <= w.
Proof.
move=> large tests.
have [r sorted] := choice (fun x => aer_order_exists (a x)).
have [c size] := choice (fun j => aer_rank_concentration mm rm tests sorted j large).
pose E j := U `&` [set x | ~ (c j <= r x j <= c j + w)].
exists (\bigcup_j E j); split; first exact (aer_rank_union size).
move=> x y ux uy gx gy.
have good z : U z -> ~ (\bigcup_j E j) z -> forall j, c j <= r z j <= c j+w.
  move=> uz gz j; apply: contrapT=> bad; apply: gz.
  by exists j=> //; split.
apply: (aer_order_match (sorted x) (sorted y))=> j.
have /andP [lx hx] := good x ux gx j.
have /andP [ly hy] := good y uy gy j.
rewrite ler_norml; apply/andP; split; by lra.
Qed.
End OrderedFibres.
