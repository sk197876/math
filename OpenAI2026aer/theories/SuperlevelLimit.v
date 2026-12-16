(** OpenAI (2026), Lemma 2.4. The lower limit estimate for
    strict superlevel sets, allowing arbitrary exceptional sets. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import RegularMeasureContinuity ExtendedRealLimitBounds
  RegularMeasureUP MeasureSplit MeasureAlmostUP MeasureAlmostBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SuperlevelLimit.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypotheses (mm : is_measure mu) (rm : is_regular_measure mu).

(** Source for [aer_superlevel_limit]: blueprint eq:lt:weak-one
    and Federer 2.1.5(1), pp. 56–57. A point of the limiting
    superlevel set belongs to all sufficiently small scales.
    Regularity permits the use of outer measure throughout. *)
Lemma aer_superlevel_limit (A P : set X) (U : R -> set X) (s : R) :
  measure_almost_everywhere mu P ->
  (forall h, 0 < h -> h <= 1 -> (mu (U h) <= s%:E)%E) ->
  (forall x, A x -> P x -> exists d, 0 < d /\ forall h, 0 < h -> h < d -> U h x) ->
  (mu A <= s%:E)%E.
Proof.
move=> ae bound eventual.
pose E (i : nat) := [set x : X | forall h : R, 0 < h -> i%:R*h <= 1 -> U h x].
have inc i j : (i <= j)%N -> E i `<=` E j.
  move=> ij x hx h hp le; apply: hx=> //.
  by apply: (le_trans _ le); rewrite ler_pM2r // ler_nat.
have card i : (mu (E i) <= s%:E)%E.
  have ip : 0 < i.+1%:R :> R by rewrite ltr0n.
  have one : 1 <= i.+1%:R :> R by rewrite ler1n.
  have hp : 0 < (1:R) / i.+1%:R by rewrite divr_gt0 // ltr01.
  have h1 : (1:R) / i.+1%:R <= 1 by rewrite ler_pdivrMr // mul1r.
  apply: (le_trans _ (bound _ hp h1)); apply: (measure_mono mm)=> x hx.
  apply: hx=> //; rewrite mul1r ler_pdivrMr // mul1r ler_nat.
  exact: leqnSn.
have cover : A `<=` (~` P) `|` (\bigcup_i E i).
  move=> x ax; case: (pselect (P x))=> px; last by left.
  have [d [dp near]] := eventual x ax px.
  pose n := Num.Def.archi_bound (1/d).
  have high : 1/d < n%:R := archi_boundP (divr_ge0 ler01 (ltW dp)).
  rewrite ltr_pdivrMr // in high.
  right; exists n=> // h hp le; apply: (near h hp).
  rewrite ltNge; apply/negP=> dh.
  by move: high; rewrite ltNge (le_trans (ler_wpM2l (ler0n R n) dh) le).
have estimate := @measure_binary_cover R X mu mm _ _ _ cover.
rewrite ae add0e in estimate.
have lim := regular_measure_continuity_below mm rm inc.
exact (le_trans estimate (extended_order_limit_upper_bound lim.2 card)).
Qed.

End SuperlevelLimit.
