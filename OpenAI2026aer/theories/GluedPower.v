(** OpenAI (2026), Proposition 7.3. The last active scale over a point *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP RealNormUP Hom Bilinear NormRegularity NormDifferentialUP
  NormClassOneUP NormDifferentialLocal NormDifferentialChain NormDifferentialLinear
  NormDifferentialDirectional NormDifferentialFiniteCalculus ProductInnerDifferential NormHigherDifferentialUP
  NormHigherDifferentialFields NormHigherDifferentialUnique NormCompactFunctionBound
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearZero
  ContinuousMultilinearNorm ContinuousMultilinearEvaluationBound
  ConcatenatedFamilies MultilinearArguments MultilinearSuccessorArguments
  NormMetric.
From Federer Require Import NormClassHigherFields NormRegularityOperations NormRegularityLocal
  NormHigherDifferentialLocal NormHigherDifferentialArithmetic NormHigherDifferentialConstant
  NormHigherDifferentialFiniteSums.

From Federer Require Import NormRegularityBilinear ScalarVectorLeibnizBound.
From OpenAI2026aer Require Import GluedJet.
From Federer Require Import NormClassHigherUP NormUniformLimitClassZero
  InnerConvex NormSuccessorContractionBound NormBoundedBilinearUP NormUniformDifferentialLimit
  CompleteMetricUP ContinuousMultilinearBanach NormGeometricSeriesUniform.
From Federer Require Import RecurrentContraction.
From OpenAI2026aer Require Import DescentScale GluedJetLimit.
From OpenAI2026aer Require Import GluedGeometric.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedPower.
Variables (R : realType) (s : R).
Local Notation r := (aer_scale_radius 2 s).
Local Notation half := (1/2:R).
Hypothesis sp : 0 < s.


(** Source for [aer_glued_power]: blueprint ce:center,
    eq:ce:geometry. With a positive tent value choose the
    predecessor of the first inactive scale. At zero use the
    estimate at every scale. *)
Lemma aer_glued_power (p : nat) (C y t : R) :
  (0 < p)%N -> 0 <= C -> 0 <= t <= s/4 ->
  (forall n, t <= r n/4 -> y <= C*(r n)^+p) ->
  y <= C*8^+p*t^+p.
Proof.
move=> pp cp /andP[tp small] bound.
case: (ltP 0 t)=> pos; last first.
  apply: le_trans _ (mulr_ge0 (mulr_ge0 cp (exprn_ge0 _ (ler0n R 8)))
    (exprn_ge0 _ tp)).
  rewrite leNgt; apply/negP=> high.
  have [n tiny] := @aer_glued_radius_small R s sp p C y pp cp high.
  have rp := (andP (@aer_glued_radius_positive R s sp n)).1.
  have low : t <= r n/4 by lra.
  by have := le_lt_trans (bound n low) tiny; rewrite ltxx.
have four : 0 < (4:R) by rewrite ltr0n.
pose P n := r n < 4*t.
have ex : exists n, P n.
  have [n tiny] := @aer_glued_radius_small R s sp 1 1 (4*t)
    (ltn0Sn 0) ler01 (mulr_gt0 four pos).
  by exists n; rewrite expr1 mul1r in tiny.
have [n hit least] := @ex_minnP P ex.
case: n hit least=> [|n] hit least.
  by rewrite /P /aer_scale_radius expr0 divr1 in hit; lra.
have on : t <= r n/4.
  have low : 4*t <= r n.
    rewrite leNgt; apply/negP=> bad.
    by have := least n bad; rewrite ltnn.
  by lra.
have high : r n <= 8*t by rewrite /P aer_scale_radius_step in hit; lra.
apply: le_trans (bound n on) _.
rewrite -mulrA -exprMn; apply: ler_wpM2l=> //.
have low := ltW (andP (@aer_glued_radius_positive R s sp n)).1.
exact (lerXn2r p low (le_trans low high) high).
Qed.

End GluedPower.

Section GluedPowerShift.
Variables (R : realType) (s : R).
Local Notation r := (aer_scale_radius 2 s).
Local Notation half := (1/2:R).
Hypothesis sp : 0 < s.


(** Source for [aer_glued_power_shift]: blueprint ce:center,
    eq:ce:geometry. To use the estimate only at small scales take
    a tail of the same sequence of radii. *)
Lemma aer_glued_power_shift (p : nat) (C y t : R) (i : nat) :
  (0 < p)%N -> 0 <= C -> 0 <= t <= r i/4 ->
  (forall n, (i <= n)%N -> t <= r n/4 -> y <= C*(r n)^+p) ->
  y <= C*8^+p*t^+p.
Proof.
move=> pp cp small bound.
have rp := (andP (@aer_glued_radius_positive R s sp i)).1.
have eqn n : r (i+n)%N = aer_scale_radius 2 (r i) n.
  by rewrite /aer_scale_radius exprD invfM mulrA.
apply: (@aer_glued_power R (r i) rp p C y t pp cp small)=> n.
rewrite -eqn; exact (bound _ (leq_addr n i)).
Qed.
End GluedPowerShift.
