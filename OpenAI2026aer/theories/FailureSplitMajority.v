(** OpenAI (2026), Lemma 7.2. The size of the surviving set of fibres. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureFiniteUnionBound
  MeasureSplit MetricClosedBalls HausdorffMeasure HausdorffRestrictedLipschitz
  LipschitzUP RealMetricBackground.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitMajority.
Variable R : realType.

(** Source for [aer_failure_split_majority]: blueprint ce:failed
    and lt:config. Remove the unmatched fibres and the
    fibres with a high tilt. The sets that are removed
    need not be measurable. *)
Lemma aer_failure_split_majority (X : choiceType) (H : set X -> \bar R) B b good high :
    is_measure H -> H B = b%:E ->
    (H (B `&` ~` good) <= (1/4:R)%:E * H B)%E ->
    (H high <= (b/4)%:E)%E ->
    ((b/2)%:E <= H (B `&` good `&` ~` high))%E.
Proof.
move=> mh value loss tilt.
pose A := B `&` good `&` ~` high.
have cover : B `<=` A `|` ((B `&` ~` good) `|` high).
  move=> x bx; case: (pselect (high x))=> yes; first by right; right.
  case: (pselect (good x))=> gx; first by left; split=> //.
  by right; left; split.
have sub : A `<=` B by move=> x [[bx _] _].
have fin : H A \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative mh _)).
  by apply: le_lt_trans (measure_mono mh sub) _; rewrite value ltry.
have hi := le_trans (measure_binary_cover mh cover)
  (leeD (lexx _) (le_trans (measure_binary_cover mh (fun _ h => h)) (leeD loss tilt))).
rewrite value -(fineK fin) -EFinM -!EFinD lee_fin in hi.
change ((b/2)%:E <= H A)%E.
rewrite -(fineK fin) lee_fin; lra.
Qed.

(** Source for [aer_failure_split_projection]: blueprint ce:failed,
    eq:ce:charge. Measure the projected set on the
    original horizontal plane. Only the Lipschitz
    bound for the graph on the horizontal image enters. *)
Lemma aer_failure_split_projection (X Y : metricType R) (m : nat)
    (A : set X) (F : X -> Y) (g : Y -> X) (b : R) :
    (forall x, A x -> g (F x) = x) ->
    is_metric_lipschitz_bound (F @` A) g 2 ->
    (b%:E <= @hausdorff_measure R X m A)%E ->
    ((b/2^+m)%:E <= @hausdorff_measure R Y m (F @` A))%E.
Proof.
move=> back lip low.
have sub : A `<=` g @` (F @` A).
  move=> x ax; exists (F x); first by exists x.
  exact (back x ax).
have high := le_trans low (le_trans
  (measure_mono (@hausdorff_measure_is_measure R X m) sub)
  (@hausdorff_lipschitz_on_bound R Y X _ g 2 m _ lip (fun _ h => h))).
have pos := exprn_gt0 m (ltr0n R 2).
have nn : (0 <= ((2^+m)^-1:R)%:E)%E by rewrite lee_fin invr_ge0 ltW.
have hi := lee_wpmul2l nn high.
by rewrite muleA -!EFinM mulVf ?lt0r_neq0 // mul1e [_*b]mulrC in hi.
Qed.
End FailureSplitMajority.
