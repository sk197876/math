(** Kolasiński, Lemma 10.5, equations (jet-bounded) and (jet-rate).
    Apply the power estimate to the actual higher differentials
    of the comparison solutions and retain a common finite bound. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric NormRegularity RegularityStatement
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearNorm ContinuousMultilinearBanach EuclideanOwnNormCompleteness
  CompleteMetricUP CoveringFamilyUP MetricClosedBalls RealPower RealPowerExponentOrder ExtendedRealBounds.
From MK2 Require Import DecayJetPowerRate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetActualLimits.
Variables (R : realType) (m k J : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation JP := (@euclidean_inner_productP R k).
Local Notation T := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation NY := (inner_norm JP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GY := (inner_norm_real_norm JP).
Local Notation U s := (@metric_open_ball R [the metricType R of T] (0%R:T) (32*s)).
Local Notation B s := (@metric_closed_ball R [the metricType R of T] (0%R:T) (s/2)).
Local Notation Z j := (@ContinuousMultilinear.space R j X Y NX NY GX GY).
Local Notation ZN j := (@ContinuousMultilinear.norm R j X Y NX NY GX GY).
Local Notation ev j := (@ContinuousMultilinear.evaluation R j X Y NX NY GX GY).
Local Notation laws j := (@ContinuousMultilinear.laws R j X Y NX NY GX GY).
Variables (v : R -> X -> Y) (zeta : R -> R) (r r1 alpha C Gamma M : R).
Local Notation D s j := (@regularity_jet R m Y _ JP (U s) (v s) j).
Local Notation p j := (1+alpha-j%:R).
Local Notation factor := ((2:R)^+10).
Local Notation K := (Gamma*C*real_power factor alpha).

Theorem mk2_10_5_actual_jet_limits :
  0 < r1 -> factor*r1 <= r -> J%:R <= alpha -> 0 <= Gamma -> 0 <= C ->
  (forall rho, 0 < rho < r -> zeta rho <= C*real_power rho alpha) ->
  (forall s t j, 0 < s < r1 -> 0 < t < r1 -> s <= t <= 2*s -> (j <= J)%N ->
    forall x, B s x -> ZN j (D s j x-D t j x) <= Gamma*real_power s (1-j%:R)*zeta (factor*s)) ->
  (forall s j, r1/4 <= s < r1 -> (j <= J)%N -> forall x, B s x -> ZN j (D s j x) <= M) ->
  let Gamma_J := extended_real_sup [set y : \bar R | exists s j x, 0 < s < r1 /\
      (j <= J)%N /\ B s x /\ y=(ZN j (D s j x))%:E] in
  (Gamma_J < +oo)%E /\
  exists F : forall j, Z j,
    forall j, (j <= J)%N ->
    (forall s, 0 < s < r1 -> ZN j (D s j 0-F j) <= 2*K*real_power s (p j)) /\
    forall e, 0 < e -> exists d, 0 < d /\ forall s, 0 < s < d -> ZN j (D s j 0-F j) < e.
Proof.
move=> r10 r_cap alphaJ Gamma0 C0 decay adjacent anchor Gamma_J.
have nested s t : s <= t -> B s `<=` B t.
  move=> st x hx; apply: le_trans hx _.
  have inv_two : 0 <= (2:R)^-1 by rewrite invr_ge0 ler0n.
  exact: (@ler_wpM2r R (2:R)^-1 inv_two _ _ st).
have centre s : 0 < s < r1 -> B s 0.
  move=> /andP[s0 _]; change (is_true (NX (0-0) <= s/2)).
  by rewrite subrr inner_norm0 divr_ge0 ?ltW ?ler0n.
have K0 : 0 <= K by rewrite !mulr_ge0 ?real_power_nonnegative.
have consequence j : exists y : Z j, (j <= J)%N ->
    (forall s, 0 < s < r1 -> forall x, B s x -> ZN j (D s j x) <= M+K*real_power r1 (p j)) /\
    (forall s, 0 < s < r1 -> ZN j (D s j 0-y) <= 2*K*real_power s (p j)) /\
    forall e, 0 < e -> exists d, 0 < d /\ forall s, 0 < s < d -> ZN j (D s j 0-y) < e.
  case: (boolP (j <= J)%N)=> inside.
  2: by exists 0.
  have exponent_le : (j%:R:R) <= alpha by apply: le_trans _ alphaJ; rewrite ler_nat.
  have norm := continuous_multilinear_norm_is_norm GY (laws j).
  have complete := @continuous_multilinear_complete_general R j X Y (Z j) NX NY GX GY (ev j) (ZN j)
    (laws j) (@euclidean_own_norm_complete R k).
  have [uniform [y rate]] := @mk2_10_5_jet_power_rate R T (Z j) (ZN j) norm
    (fun s => B s) (fun s => D s j) 0 r r1 alpha C Gamma M zeta j complete r10 r_cap exponent_le Gamma0 C0
    decay nested centre (fun s t sr tr st => adjacent s t j sr tr st inside) (fun s sr => anchor s j sr inside).
  by exists y; split.
pose F j := sval (cid (consequence j)).
have data j := svalP (cid (consequence j)).
split; last by exists F=> j inside; exact: (data j inside).2.
apply: le_lt_trans _ (ltry (M+K*(1+real_power r1 (1+alpha)))).
apply: extended_real_sup_least=> y [s [j [x [sr [inside [Bx ->]]]]]].
rewrite lee_fin.
apply: le_trans ((data j inside).1 s sr x Bx) _.
rewrite lerD2l; apply: (@ler_wpM2l R K K0).
have p1 : 1 <= p j.
  rewrite lerBrDr lerD2l; apply: le_trans _ alphaJ; by rewrite ler_nat.
have p0 := lt_le_trans ltr01 p1.
case: (leP r1 1)=> r1_le.
- have h := @real_power_monotone R r1 1 (p j) (ltW r10) r1_le p0.
  rewrite real_power_one_base in h.
  apply: le_trans h _; by rewrite lerDl real_power_nonnegative.
have power_le : p j <= 1+alpha by rewrite lerBlDr lerDl ler0n.
apply: le_trans (@real_power_exponent_order_above_one R r1 (p j) (1+alpha) (ltW r1_le) power_le) _.
by rewrite lerDr ler01.
Qed.

End DecayJetActualLimits.
