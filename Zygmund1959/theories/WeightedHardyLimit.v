(** Zygmund (1959), volume I, Chapter I, (9.16).
    Bound the truncated output integrals before passing to the limit,
    then cancel the output norm with the exact coefficient. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal lra.
From Federer Require Import RealPower RealPowerContinuity ExtendedRealOrderLimit ExtendedRealLimitBounds.
From Zygmund1959 Require Import WeightedHardyPower.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section WeightedHardyLimit.
Variables (R : realType) (r s A : R) (d e : nat -> R) (D : \bar R).

Theorem zygmund_I_9_16_limit_of_truncated_holder :
  1 < r -> s < r-1 -> 0 <= A ->
  (forall n, 0 <= d n) -> (forall n, 0 <= e n) ->
  extended_increases_to (fun n => (d n)%:E) D ->
  (forall eps, 0 < eps -> exists N, forall n, (N <= n)%N -> e n < eps) ->
  (forall n, d n <= e n+(r/(r-1-s))*real_power A r^-1*real_power (d n) ((r-1)/r)) ->
  exists v : R, D = v%:E /\ 0 <= v /\ v <= real_power (r/(r-1-s)) r*A.
Proof.
move=> r1 s_max A0 d0 e0 [increases limit] error_zero estimate.
pose C := r/(r-1-s).
have C0 : 0 < C by rewrite /C divr_gt0 ?subr_gt0 //; exact: lt_trans ltr01 r1.
have theta0 : 0 < (r-1)/r by rewrite divr_gt0 ?subr_gt0 //; exact: lt_trans ltr01 r1.
have [N small] := error_zero 1 ltr01.
pose bound := Num.max 2 (real_power (2*C) r*A).
have truncated n (Nn : (N <= n)%N) : d n <= bound.
  apply: le_trans (@zygmund_I_9_16_truncated_holder_bound R r s A (d n) (e n)
    r1 s_max A0 (d0 n) (e0 n) (estimate n)) _.
  rewrite ge_max.
  apply/andP; split.
  - have left_le : 2 <= bound by rewrite /bound le_max lexx.
    apply: le_trans _ left_le.
    have small_n := small n Nn.
    by lra.
  by rewrite /bound le_max lexx orbT.
have up n : ((d n)%:E <= D)%E.
  rewrite leNgt; apply/negP=> above.
  have [M below] := limit.2 _ above.
  pose p := maxn M n.
  have large := increases n p (leq_maxr M n).
  have smaller := below p (leq_maxl M n).
  by move: smaller; rewrite ltNge large.
have upper : (D <= bound%:E)%E.
  apply: (@extended_order_limit_upper_bound R _ _ _ limit)=> n.
  pose k := maxn N n.
  apply: le_trans (increases n k (leq_maxr N n)) _.
  by rewrite lee_fin; exact: truncated k (leq_maxl N n).
have D0 : (0 <= D)%E.
  apply: (@extended_order_limit_lower_bound R _ _ _ limit)=> n.
  by rewrite lee_fin.
have fin : D \is a fin_num by rewrite ge0_fin_numE //; exact: le_lt_trans upper (ltry _).
pose v := fine D.
have Dv : D = v%:E by rewrite /v fineK.
have v0 : 0 <= v by rewrite Dv lee_fin in D0.
have d_le n : d n <= v by have h := up n; rewrite Dv lee_fin in h.
pose B := C*real_power A r^-1*real_power v ((r-1)/r).
have fixed n : d n <= e n+B.
  apply: le_trans (estimate n) _.
  rewrite lerD2l.
  apply: (@ler_wpM2l R (C*real_power A r^-1) (mulr_ge0 (ltW C0) (real_power_nonnegative _ _))).
  exact: real_power_monotone (d0 n) (d_le n) theta0.
have no_error : v <= B.
  rewrite leNgt; apply/negP=> v_large.
  have gap0 : 0 < (v-B)/2 by rewrite divr_gt0 ?subr_gt0 ?ltr0n.
  have [M small_error] := error_zero _ gap0.
  have below_v : ((B+(v-B)/2)%:E < D)%E by rewrite Dv lte_fin; lra.
  have [K larger] := limit.1 _ below_v.
  pose n := maxn M K.
  have le_d := larger n (leq_maxr M K).
  have lt_e := small_error n (leq_maxl M K).
  have le_fixed := fixed n.
  rewrite lte_fin in le_d.
  lra.
exists v; split=> //; split=> //.
exact: (@zygmund_I_9_16_absorb_holder R r s A v r1 s_max A0 v0 no_error).
Qed.

End WeightedHardyLimit.
