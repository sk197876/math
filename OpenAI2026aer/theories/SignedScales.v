(** OpenAI (2026), Theorem 3.1. Reduction to a smaller open chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import IntegralCauchy FluxWindow FluxWindowRange.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SignedScales.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation log0 := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).

Variables (k kappa : R).
Local Notation r t := (E (-(kappa* t))).

(** Source for [aer_signed_scales]: blueprint eq:st:gamma
    and eq:sx:signed:smallness. The open part of the
    chart will be cut down to radius eight times the
    radius of the parent ball. *)
Lemma aer_signed_scales :
    0 <= k -> 0 < kappa ->
    exists t0, 1 < t0 /\ forall t, t0 <= t ->
    [ /\ r t <= 1, 16* k* r t <= 1 & k*(8* r t) <= 1/6 ].
Proof.
move=> kn kp.
exists (Num.max 2 (48* k/kappa)); split; first by rewrite lt_max ltr1n.
move=> t; rewrite ge_max=> /andP[t2 size].
have tp := lt_le_trans (ltr0n R 2) t2.
have one : r t <= 1 by rewrite -(real_exponential_zero laws) real_exponential_order
  oppr_le0 mulr_ge0 ?ltW.
have big : 48* k* r t <= 1.
  rewrite ler_pdivrMr // [t* kappa]mulrC in size.
  rewrite real_exponential_negative_inverse ler_pdivrMr ?(real_exponential_positive laws) //
    mul1r.
  by apply: le_trans size _; apply: le_trans _ (real_exponential_tangent laws _); rewrite lerDr ler01.
have nonneg := mulr_ge0 kn (ltW (real_exponential_positive laws (-(kappa* t)))).
rewrite -mulrA in big.
split=> //; first by rewrite -mulrA; lra.
by rewrite mulrCA; lra.
Qed.

(** Source for [aer_signed_local_scales]: blueprint
    eq:sx:signed:smallness. The flat case retains
    the bound on the working radius. *)
Lemma aer_signed_local_scales (p h l t : R) :
    0 <= k -> 0 <= h -> 0 < l -> l <= p ->
    16* k* r t <= 1 -> (k = 0 \/ p+h <= r t) ->
    k* l <= 1 /\ k* h <= 1/16.
Proof.
move=> kn hn lp pl tiny [->|size].
- by rewrite !mul0r; split; lra.
have ln := ltW lp.
have use1 : l <= r t by lra.
have use2 : h <= r t by lra.
have near := ler_wpM2l kn use1.
have small := ler_wpM2l kn use2.
by rewrite -mulrA in tiny; split; lra.
Qed.
End SignedScales.
