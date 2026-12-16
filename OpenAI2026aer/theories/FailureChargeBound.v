(** OpenAI (2026), Lemma 7.2. Total variation and tilt on the same closed disk. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import CoveringFamilyUP MeasureUP MeasureBasic MeasureRestriction MeasurePushforward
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
Section FailureChargeBound.
Variables (R : realType) (X Y : metricType R).
Variables (rho : set X -> \bar R) (nu : set Y -> \bar R) (psi : X -> Y).
Local Notation ob := (@metric_open_ball R X).
Local Notation cb := (@metric_closed_ball R X).

(** Source for [aer_failure_charge_bound]: blueprint ce:failed
    and eq:ce:limits. On the half disk, a single local
    bound controls the sum of the three measures. *)
Theorem aer_failure_charge_bound (x : X) (r s A b : R) :
    is_measure rho -> is_measure nu -> 0 <= A -> 0 < r -> s < r ->
    (rho (ob x r) <= A%:E* nu (psi @` ob x (4* r)))%E ->
    (nu (psi @` ob x (4* r)) <= b%:E)%E ->
    (rho (cb x s) + nu (psi @` cb x s) <= ((1+A)* b)%:E)%E.
Proof.
move=> mr mn an rp small growth high.
have sub : cb x s `<=` ob x r by move=> y hy; exact (le_lt_trans hy small).
have wide : psi @` cb x s `<=` psi @` ob x (4* r).
  move=> _ [z cz <-]; exists z=> //.
  by apply: lt_trans (sub z cz) _; lra.
have low := le_trans (measure_mono mr sub) growth.
have cost := le_trans low (lee_wpmul2l (ltac:(by rewrite lee_fin) : (0 <= A%:E)%E) high).
by rewrite mulrDl mul1r [b+_]addrC EFinD EFinM; exact (leeD cost
  (le_trans (measure_mono mn wide) high)).
Qed.
End FailureChargeBound.
