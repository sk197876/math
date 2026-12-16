(** OpenAI (2026), Lemma 2.5. Select the integer by the
    weak estimate for the count on the intermediate ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import RegularMeasureContinuity ExtendedRealLimitBounds
  RegularMeasureUP MeasureSplit MeasureAlmostUP MeasureAlmostBasic.
From OpenAI2026aer Require Import CountGap.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CountSelection.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypothesis mm : is_measure mu.
Variable U : set X.
Variable f : X -> R.
Variables (W B c : R).
Local Notation err q := (U `&` [set x | f x <> q%:R]).
Local Notation bad t := (U `&` [set x | t < `|f x-c|]).
Hypotheses (volume : mu U = W%:E) (bn : 0 <= B) (small : 16*B < W)
  (natural : measure_almost_everywhere mu
    [set x | U x -> exists j : nat, f x = j%:R])
  (weak : forall t : R, 0 < t -> (mu (bad t) <= (B/t)%:E)%E).

(** Source for [aer_count_near]: blueprint eq:lt:count-exception.
    The set of points where the count is within one eighth of
    the centre has positive measure after the null set is removed. *)
Lemma aer_count_near :
  exists q : nat, `|q%:R-c| <= 1/8.
Proof.
apply: contrapT=> none.
pose P := [set x | U x -> exists j : nat, f x = j%:R].
have cover : U `<=` (~` P) `|` (bad (1/8)).
  move=> x ux; case: (pselect (P x))=> px; last by left.
  have [j eq] := px ux.
  right; split=> //=; rewrite eq ltNge.
  by apply/negP=> le; apply: none; exists j.
have bd := @measure_binary_cover R X mu mm _ _ _ cover.
rewrite volume natural add0e in bd.
have hp : 0 < (1:R)/8 by rewrite divr_gt0 ?ltr01 ?ltr0n.
have := le_trans bd (weak hp).
rewrite lee_fin ler_pdivlMr //.
rewrite mul1r ler_pdivrMr ?ltr0n //.
move=> low.
have step : B*8 <= 16*B by rewrite mulrC; apply: (ler_wpM2r bn); rewrite ler_nat.
by move: small; rewrite ltNge (le_trans low step).
Qed.

(** Source for [aer_count_exception]: blueprint eq:lt:scalar-mass.
    Every other count is at distance greater than one half
    from the centre, outside the exceptional null set. *)
Lemma aer_count_exception (q : nat) :
  `|q%:R-c| <= 1/8 -> (mu (err q) <= (2*B)%:E)%E.
Proof.
move=> qc.
pose P := [set x | U x -> exists j : nat, f x = j%:R].
have cover : err q `<=` (~` P) `|` (bad (1/2)).
  move=> x [ux ne]; case: (pselect (P x))=> px; last by left.
  have [j eq] := px ux.
  right; split=> //=; rewrite eq ltNge.
  apply/negP=> le; apply: ne.
  by rewrite eq (aer_count_identification le qc).
have bd := @measure_binary_cover R X mu mm _ _ _ cover.
rewrite natural add0e in bd.
have hp : 0 < (1:R)/2 by rewrite divr_gt0 ?ltr01 ?ltr0n.
apply: (le_trans bd); apply: (le_trans (weak hp)).
by rewrite lee_fin mul1r invrK mulrC.
Qed.

(** Source for [aer_count_selection]: blueprint lt:scalar.
    The error in the centre is proportional to the weak
    constant, including the case when it vanishes. *)
Theorem aer_count_selection :
  exists q : nat, [ /\ `|q%:R-c| <= 1/8,
    `|q%:R-c| * W <= 4*B & (mu (err q) <= (2*B)%:E)%E ].
Proof.
have [q qc] := aer_count_near.
have ex := aer_count_exception qc.
exists q; split=> //.
apply: (aer_count_centre_error (normr_ge0 _) bn small)=> gap.
pose t := `|q%:R-c|/2.
have tp : 0 < t by rewrite /t divr_gt0 // ltr0n.
have cover : U `<=` (err q) `|` (bad t).
  move=> x ux; case: (pselect (f x = q%:R))=> fq; last by left; split.
  right; split=> //=; rewrite fq /t.
  by rewrite ltr_pdivrMr ?ltr0n // -{1}(mulr1 `|q%:R-c|) ltr_pM2l // ltr1n.
have bd := @measure_binary_cover R X mu mm _ _ _ cover.
rewrite volume in bd.
by move: (le_trans bd (leeD ex (weak tp))); rewrite -EFinD lee_fin.
Qed.
End CountSelection.
