(** OpenAI (2026), Section 5. The moment of the remaining wells. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealMetricBackground MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureSupport
  RadonMeasureUP RadonSupport SummableRealFunctionUP SummableRealArithmetic.
From OpenAI2026aer Require Import RealIntegrals IntegralCauchy.

From Federer Require Import StieltjesDistributionFunction.

From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric InnerNormedTopology.
From OpenAI2026aer Require Import ExcessWells ExcessWellsMerge.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessIntegratedMove.
Variables (R : realType) (n : nat) (X : choiceType) (mu : set X -> \bar R).
Local Notation hZ := (@euclidean_inner_productP R n).
Local Notation Z := (inner_metric_space hZ).
Local Notation V := (R_n R n).
Variables (s a : R) (g : X -> R) (z : X -> Z).
Local Notation int f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Local Notation M := (@aer_excess_moment R n s).
Local Notation val0 W := (fun x => a*(g x*M W (z x))).
Variables (I C S p : R) (W W1 : seq V) (m u v : R).
Local Notation gap := (S* p*Num.sqrt I).
Local Notation b := ((size W).+1%:R:R).

(** Source for [aer_excess_integrated_move]: blueprint eq:ex:merge-rule.
    The two Gaussian moments use the same weight. Its
    mass bounds the contribution of the squared gap. *)
Theorem aer_excess_integrated_move :
    is_measure mu -> 0 < s -> 0 <= a -> (forall x, 0 <= g x) ->
    0 <= I -> 2*b <= C -> 2*(a* m) <= C -> 0 <= u ->
    uniq W -> uniq W1 ->
    (forall x, x \in W -> exists y, y \in W1 /\ mdist (x : Z) y <= gap) ->
    int g m -> int (val0 W) u -> int (val0 W1) v ->
    v <= C*(u+S^+2* p^+2*I).
Proof.
move=> mm sp an gn ip c1 c2 un uq uq1 transfer ig iu iv.
have route x (wx : x \in W) : exists y, y \in W1 /\ inner_norm hZ (x-y) <= gap.
  have [y [wy dist]] := transfer x wx.
  by exists y; split=> //; rewrite -inner_metric_distanceE.
have bound := real_total_integral_scale mm 2 (real_total_integral_add mm
  (real_total_integral_scale mm b iu)
  (real_total_integral_scale mm (a*gap^+2) ig)).
have step : v <= 2*(b*u+a*gap^+2* m).
  apply: (real_total_integral_le mm iv bound)=> x.
  have le := @aer_excess_moment_merge R n s W sp uq W1 (z x) gap uq1 route.
  have pos := mulr_ge0 an (gn x).
  apply: (le_trans _ (le_trans (ler_wpM2l pos le) _));
    by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
have exact0 : 2*(b*u+a*gap^+2* m) = 2*b*u+2*(a* m)*(S^+2* p^+2*I).
  by rewrite !exprMn sqr_sqrtr //; ring.
apply: (le_trans step); rewrite exact0 mulrDr.
apply: lerD; first exact (ler_wpM2r un c1).
exact (ler_wpM2r (mulr_ge0 (mulr_ge0 (sqr_ge0 S) (sqr_ge0 p)) ip) c2).
Qed.
End ExcessIntegratedMove.
