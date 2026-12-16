(** Kolasiński, Lemma 10.5, equations (jet-dyadic), (jet-bounded)
    and (jet-rate). Insert the decay of zeta at the radius
    with factor 2^10, then apply the dyadic estimates. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals topology ring.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP RealPower RealPowerContinuity RealPowerSuccessor.
From MK2 Require Import DecayJetRadiusLimits DecayJetUniformBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetPowerRate.
Variables (R : realType) (X : Type) (Y : lmodType R) (N : Y -> R) (hN : is_real_norm N).
Variables (B : R -> set X) (f : R -> X -> Y) (x0 : X).
Variables (r r1 alpha C Gamma M : R) (zeta : R -> R) (j : nat).
Local Notation p := (1+alpha-j%:R).
Local Notation factor := ((2:R)^+10).
Local Notation K := (Gamma*C*real_power factor alpha).

Theorem mk2_10_5_jet_power_rate :
  is_complete_metric_space [the metricType R of real_norm_metric_space hN] ->
  0 < r1 -> factor*r1 <= r -> j%:R <= alpha -> 0 <= Gamma -> 0 <= C ->
  (forall rho, 0 < rho < r -> zeta rho <= C*real_power rho alpha) ->
  (forall s t, s <= t -> B s `<=` B t) -> (forall s, 0 < s < r1 -> B s x0) ->
  (forall s t, 0 < s < r1 -> 0 < t < r1 -> s <= t <= 2*s -> forall x, B s x ->
    N (f s x-f t x) <= Gamma*real_power s (1-j%:R)*zeta (factor*s)) ->
  (forall s, r1/4 <= s < r1 -> forall x, B s x -> N (f s x) <= M) ->
  (forall s, 0 < s < r1 -> forall x, B s x -> N (f s x) <= M+K*real_power r1 p) /\
  exists v : Y, (forall s, 0 < s < r1 -> N (f s x0-v) <= 2*K*real_power s p) /\
    forall e, 0 < e -> exists d, 0 < d /\ forall s, 0 < s < d -> N (f s x0-v) < e.
Proof.
move=> complete r10 r_cap deg Gamma0 C0 decay nested centre adjacent anchor.
have factor0 : 0 < factor := exprn_gt0 10 (@ltr0n R 2).
have p1 : 1 <= p by rewrite lerBrDr lerD2l.
have p0 := lt_le_trans ltr01 p1.
have K0 : 0 <= K by rewrite !mulr_ge0 ?real_power_nonnegative.
have adjacent_power s t : 0 < s < r1 -> 0 < t < r1 -> s <= t <= 2*s ->
    forall x, B s x -> N (f s x-f t x) <= K*real_power s p.
  move=> sr tr st x Bx; have [s0 s1] := andP sr.
  have within : factor*s < factor*r1 by rewrite ltr_pM2l.
  have renormalised : 0 < factor*s < r.
    by rewrite (mulr_gt0 factor0 s0) (lt_le_trans within r_cap).
  apply: le_trans (adjacent _ _ sr tr st x Bx) _.
  have h := @ler_wpM2l R (Gamma*real_power s (1-j%:R)) (mulr_ge0 Gamma0 (real_power_nonnegative _ _))
    _ _ (decay _ renormalised).
  have identity : Gamma*real_power s (1-j%:R)*(C*real_power (factor*s) alpha) =
      K*real_power s p.
    rewrite (@real_power_product R factor s alpha (ltW factor0) (ltW s0)).
    have order : (1-j%:R)+alpha=p by ring.
    rewrite -order (@real_power_add_exponents_positive R s (1-j%:R) alpha s0); ring.
  by rewrite identity in h.
split.
- apply: (@mk2_10_5_jet_bounded_of_adjacent_scales R X Y N hN B f r1 p K M r10 p1 K0 nested _ anchor).
  move=> s sr st x Bx; have [s0 _] := andP sr.
  have t0 : 0 < 2*s by rewrite mulr_gt0 ?ltr0n.
  have s_t : s <= 2*s by rewrite -[leLHS]mul1r ler_pM2r ?ler1n.
  exact: (adjacent_power _ _ sr (andb_true_intro (conj t0 st))
    (andb_true_intro (conj s_t (lexx _))) x Bx).
have [v bound] := @mk2_10_5_jet_limit_of_adjacent_scales R Y N hN (fun s => f s x0)
  r1 p K complete r10 p1 K0 (fun s t sr tr st => adjacent_power s t sr tr st x0 (centre s sr)).
exists v; split=> // e e0.
pose power := e/(2*K+1).
have aux0 : 0 < 2*K+1.
  have h : (0:R) <= 2*K by rewrite mulr_ge0 ?ler0n.
  have enlarge : (1:R) <= 2*K+1 by rewrite addrC lerDl.
  exact: lt_le_trans ltr01 enlarge.
have power0 : 0 < power by rewrite /power divr_gt0.
pose d := Num.min r1 (real_power power p^-1).
have root0 : 0 < real_power power p^-1 := real_power_strictly_positive _ power0.
exists d; split; first by rewrite /d lt_min r10 root0.
move=> s /andP[s0]; rewrite /d lt_min=> /andP[sr s_power].
have h := bound s (andb_true_intro (conj s0 sr)).
have small_pow := @real_power_strict_monotone R s (real_power power p^-1) p (ltW s0) s_power p0.
rewrite (@real_power_inverse_power R power p (ltW power0) p0) in small_pow.
have cap : 2*K <= 2*K+1 by rewrite lerDl ler01.
have positive : 0 <= 2*K by rewrite mulr_ge0 ?ler0n.
apply: le_lt_trans (le_trans h (ler_pM positive (real_power_nonnegative _ _) cap (lexx _))) _.
by rewrite mulrC -ltr_pdivlMr.
Qed.

End DecayJetPowerRate.
