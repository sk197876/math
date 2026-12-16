(** OpenAI (2026), Lemma 7.2. Area in horizontal coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction MeasurePushforward
  RealMetricBackground MetricClosedBalls HausdorffMeasure HausdorffRestrictedLipschitz
  LipschitzUP BorelRegularMeasureUP TopologicalBorel MeasureIntegralUP
  SummableRealFunctionUP PartialFunctionBasic RealSubsetIntegralGraph RestrictedIntegralIdentity
  ExtendedRealOrderTopology MeasureSubsetIntegral BorelFunctionUP FiniteDominatedNonnegativeIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureBaseArea.
Variable R : realType.
Variables (X Y : metricType R) (m : nat).
Local Notation HX := (@hausdorff_measure R X m).
Local Notation HY := (@hausdorff_measure R Y m).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variables (K : set X) (F : X -> Y) (G : Y -> X).
Local Notation nu := (measure_pushforward F (measure_restrict HX K)).

(** Source for [aer_failure_base_area]: blueprint ce:failed,
    eq:ce:physicalparameters. Use the Lipschitz bound in
    each direction on the compact part of the graph. *)
Theorem aer_failure_base_area (a b : R) (D : set Y) :
    (forall x, K x -> G (F x) = x) -> D `<=` F @` K ->
    is_metric_lipschitz_bound K F a ->
    is_metric_lipschitz_bound (F @` K) G b ->
    forall A, (measure_restrict HY D A <= (a^+m)%:E* nu A)%E /\
      (nu A <= (b^+m)%:E* HY A)%E.
Proof.
move=> back sub lf lg A.
pose Z := K `&` (F @^-1` A).
have lower : D `&` A `<=` F @` Z.
  move=> y [dy ay]; have [x kx xy] := sub y dy.
  exists x; last exact xy.
  split; first exact kx.
  change (A (F x)); by rewrite xy.
have upper : Z `<=` G @` (F @` Z).
  move=> x zx; exists (F x); first by exists x.
  exact (@back x zx.1).
have inside : F @` Z `<=` F @` K by move=> y [x zx <-]; exists x=> //; exact zx.1.
have cap : F @` Z `<=` A by move=> y [x zx <-]; exact zx.2.
split.
- apply: (le_trans (measure_mono (@hausdorff_measure_is_measure R Y m) lower)).
  exact (@hausdorff_lipschitz_on_bound R X Y K F a m Z lf (fun _ z => z.1)).
apply: (le_trans (measure_mono (@hausdorff_measure_is_measure R X m) upper)).
apply: (le_trans (@hausdorff_lipschitz_on_bound R Y X _ G b m _ lg inside)).
apply: lee_wpmul2l; last exact (measure_mono (@hausdorff_measure_is_measure R Y m) cap).
rewrite lee_fin; exact (exprn_ge0 m lg.1).
Qed.
End FailureBaseArea.
