(** OpenAI (2026), Lemma 2.7. Locate one scalar rank.
    Continuity from below holds for arbitrary sets. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic RegularMeasureContinuity
  ExtendedRealLimitBounds RegularMeasureUP MeasureSplit MeasureAlmostUP MeasureAlmostBasic.
From OpenAI2026aer Require Import SuperlevelLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OrderInterval.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypotheses (mm : is_measure mu) (rm : is_regular_measure mu).
Variable U : set X.
Variable r : X -> R.
Variables b w : R.
Hypothesis large : (b%:E < mu U)%E.
Local Notation below t := (U `&` [set x | r x <= t]).
Local Notation above t := (U `&` [set x | t <= r x]).

(** Source for [aer_order_bounded_part]: blueprint lt:config
    and Federer (1969), 2.1.5(1), pp. 56–57. A bounded interval
    contains the values of the rank on a set of volume above b. *)
Lemma aer_order_bounded_part :
  exists M : R, (b%:E < mu (U `&` [set x | (`|r x| <= M)%R]))%E.
Proof.
pose E (j : nat) := U `&` [set x | `|r x| <= j%:R].
have inc i j : (i <= j)%N -> E i `<=` E j.
  move=> ij x [ux rx]; split=> //.
  by apply: (le_trans rx); rewrite ler_nat.
have lim := regular_measure_continuity_below mm rm inc.
have sub : U `<=` \bigcup_j E j.
  move=> x ux; exists (Num.Def.archi_bound `|r x|)=> //; split=> //.
  exact (ltW (archi_boundP (normr_ge0 (r x)))).
apply: contrapT=> no.
have bound j : (mu (E j) <= b%:E)%E.
  rewrite leNgt; apply/negP=> hi; apply: no; by exists j%:R.
have high := le_trans (measure_mono mm sub) (extended_order_limit_upper_bound lim.2 bound).
by move: large; rewrite ltNge high.
Qed.
Hypothesis gap : forall t h : R, 0 < h ->
  (mu (below t) <= b%:E)%E \/ (mu (above (t+(w+h))%R) <= b%:E)%E.
Local Notation D := [set t : R | (mu (below t) <= b%:E)%E].

(** Source for [aer_order_cut]: blueprint lt:config,
    one-sided tests. Take the supremum of the thresholds
    for which the lower tail has small outer measure. *)
Lemma aer_order_cut : has_sup D.
Proof.
have [M big] := aer_order_bounded_part.
split.
- exists (-M-(w+1)); case: (@gap (-M-(w+1)) 1 ltr01)=> //.
  rewrite subrK=> hi.
  have sub : (U `&` [set x | `|r x| <= M]) `<=` above (-M).
    by move=> x [ux rx]; split=> //; have : `|r x| <= M := rx; rewrite ler_norml=> /andP [].
  by move: big; rewrite ltNge (le_trans (measure_mono mm sub) hi).
exists M=> t tiny.
case: (leP t M)=> // mt.
have sub : (U `&` [set x | `|r x| <= M]) `<=` below t.
  move=> x [ux rx]; split=> //; apply: (le_trans _ (ltW mt)).
  by have : `|r x| <= M := rx; rewrite ler_norml=> /andP [].
by move: big; rewrite ltNge (le_trans (measure_mono mm sub) tiny).
Qed.
(** Source for [aer_order_interval]: blueprint lt:config.
    For every larger transition width use the two half-lines
    at the cut. Passing to the limit includes width zero. *)
Theorem aer_order_interval :
  exists c : R, (mu (U `&` [set x | ~ (c <= r x <= c+w)%R]) <= (2*b)%:E)%E.
Proof.
pose c := sup D.
have hs := aer_order_cut.
pose A := U `&` [set x | r x < c].
pose B := U `&` [set x | c+w < r x].
have left : (mu A <= b%:E)%E.
  apply: (aer_superlevel_limit (U:=fun h => below (c-h)) mm rm
    (measure_almost_everywhere_true mm)).
  - move=> h hp _; have [t tiny near] := sup_adherent hp hs.
    apply: (le_trans _ tiny); apply: (measure_mono mm)=> x [ux rx]; split=> //.
    exact (le_trans rx (ltW near)).
  move=> x [ux rx] _; exists (c-r x); split; first by rewrite subr_gt0.
  move=> h hp hd; split=> //; have goal : r x <= c-h by lra.
  exact goal.
have right : (mu B <= b%:E)%E.
  apply: (aer_superlevel_limit (U:=fun h => above (c+h+(w+h))) mm rm
    (measure_almost_everywhere_true mm)).
  - move=> h hp _; case: (@gap (c+h) h hp)=> // tiny.
    have hi : c+h <= c := ub_le_sup hs.2 tiny.
    by rewrite leNgt ltrDl hp in hi.
  move=> x [ux rx] _; exists ((r x-(c+w))/2); split.
  - by rewrite divr_gt0 ?ltr0n // subr_gt0.
  move=> h hp hd; split=> //.
  rewrite ltr_pdivlMr ?ltr0n // in hd.
  have goal : c+h+(w+h) <= r x by lra.
  exact goal.
exists c.
have cover : U `&` [set x | ~ (c <= r x <= c+w)] `<=` A `|` B.
  move=> x [ux bad]; case: (ltP (r x) c)=> xc; first by left; split.
  right; split=> //; rewrite /= ltNge; apply/negP=> hi.
  by apply: bad; apply/andP; split.
have hi := le_trans (measure_binary_cover mm cover) (leeD left right).
by rewrite -EFinD -mulr2n -mulr_natl in hi.
Qed.
End OrderInterval.
