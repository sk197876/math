(** Federer (1969), 4.5.15, p. 511. Positivity, monotonicity,
    and the finite-power estimate for the log-log profile. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals lra ring.
From Federer Require Import RealExponentialUP RealExponentialSealed RealExponentialLaws
  RealPower RealPowerContinuity RealPowerLogarithm SubgraphCriticalLogProfile.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCriticalProfileBounds.
Variable R : realType.
Local Notation exp := (@RealExponential.exponential R).
Local Notation log := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation e := (exp 1).
Local Notation k := (@subgraph_critical_log_radius R).
Local Notation h := (@subgraph_critical_log_profile R).
Local Notation decay := (@subgraph_critical_log_decay R).

Local Lemma critical_log_argument (r : R) : 0 < r -> 0 < 1+r^-1.
Proof. by move=> hr; rewrite addr_gt0 ?ltr01 ?invr_gt0. Qed.

Local Lemma critical_log_inner_positive (r : R) : 0 < r -> 0 < log (1+r^-1).
Proof.
move=> hr; have hp := critical_log_argument hr.
by rewrite -(@real_logarithm_one R) ltNge (real_logarithm_order hp ltr01)
  -ltNge ltrDl invr_gt0.
Qed.

(** Source for [subgraph_critical_log_decay_positive]: the
    differentiated profile in Federer 4.5.15, p. 511. *)
Lemma subgraph_critical_log_decay_positive (r : R) : 0 < r -> 0 < decay r.
Proof.
by move=> hr; rewrite /decay invr_gt0 !mulr_gt0 ?addr_gt0
  ?ltr01 ?hr ?critical_log_inner_positive.
Qed.

(** Source for [subgraph_critical_log_profile_positive]: the
    radius of support of the height in Federer 4.5.15, p. 511. *)
Lemma subgraph_critical_log_profile_positive (r : R) :
  0 < r < k -> 0 < h r.
Proof.
move=> hr.
have [hBig hVal] := @subgraph_critical_log_profile_inner R r hr.
have hArg := critical_log_argument (andP hr).1.
have hLog := critical_log_inner_positive (andP hr).1.
have he := real_exponential_positive laws 1.
have hOne : 1 < log (1+r^-1).
  by rewrite -{1}(real_logarithm_exponential laws 1) ltNge (real_logarithm_order hArg he) -ltNge.
by rewrite hVal -(@real_logarithm_one R) ltNge (real_logarithm_order hLog ltr01) -ltNge.
Qed.

(** Source for [subgraph_critical_log_profile_nonnegative]:
    the positive height and its vanishing exterior in Federer
    4.5.15, p. 511. *)
Lemma subgraph_critical_log_profile_nonnegative (r : R) : 0 < r -> 0 <= h r.
Proof.
move=> hr; case: (ltP r k)=> hk.
- exact: (ltW (@subgraph_critical_log_profile_positive r (introT andP (conj hr hk)))).
- by rewrite (subgraph_critical_log_profile_outer hk).
Qed.

(** Source for [subgraph_critical_log_profile_antitone]: the radial
    log-log height in Federer 4.5.15, p. 511. This order is used
    when the height is truncated near the origin. *)
Lemma subgraph_critical_log_profile_antitone (r s : R) :
  0 < r -> r <= s -> h s <= h r.
Proof.
move=> hr hrs.
have hs := lt_le_trans hr hrs.
have hInv : s^-1 <= r^-1 by rewrite lef_pV2 ?posrE.
have hArg : 1+s^-1 <= 1+r^-1 by rewrite lerD2l.
have hMax : Num.max (1+s^-1) e <= Num.max (1+r^-1) e.
  rewrite ge_max; apply/andP; split.
  - apply: (le_trans hArg); by rewrite le_max lexx.
  - by rewrite le_max lexx orbT.
have hB (x : R) : e <= Num.max (1+x^-1) e by rewrite le_max lexx orbT.
have hPos x : 0 < Num.max (1+x^-1) e :=
  lt_le_trans (real_exponential_positive laws 1) (hB x).
have hLog x : 0 < log (Num.max (1+x^-1) e).
  apply: lt_le_trans ltr01 _.
  by rewrite -{1}(real_logarithm_exponential laws 1)
    (real_logarithm_order (real_exponential_positive laws 1) (hPos x)).
by rewrite /h (real_logarithm_order (hLog s) (hLog r))
  (real_logarithm_order (hPos s) (hPos r)).
Qed.

(** Source for [subgraph_critical_log_profile_power_bound]:
    the finite L^q conclusion used with the example in Federer
    4.5.15, p. 511. On the active branch use
    log L <= q L^(1/q) and L = log(1+1/r) <= 1/r. *)
Lemma subgraph_critical_log_profile_power_bound (q r : R) :
  0 < q -> 0 < r < k ->
  real_power (h r) q <= real_power q q * r^-1.
Proof.
move=> hq hBand.
have hr := (andP hBand).1.
have [_ eh] := @subgraph_critical_log_profile_inner R r hBand.
pose L := log (1+r^-1).
have hL : 0 < L := critical_log_inner_positive hr.
have hLi : L <= r^-1.
  have hT := real_logarithm_tangent (critical_log_argument hr).
  have eL : 1+r^-1-1 = r^-1 by ring.
  by rewrite eL in hT.
pose v := real_power L q^-1.
have hv : 0 < v := real_power_strictly_positive _ hL.
have hT := real_logarithm_tangent hv.
rewrite /v (real_logarithm_power q^-1 hL) in hT.
have hLe : q^-1 * log L <= v.
  apply: (le_trans hT).
  by rewrite lerBlDr lerDl.
have hHeight : h r <= q*v.
  have hMul := ler_wpM2l (ltW hq) hLe.
  by rewrite mulrA mulfV ?gt_eqF // mul1r /L -eh in hMul.
have hPow := real_power_monotone
  (ltW (@subgraph_critical_log_profile_positive r hBand)) hHeight hq.
have hProd := @real_power_product R q v q (ltW hq) (ltW hv).
have hInv := @real_power_inverse_power R L q (ltW hL) hq.
rewrite hProd /v hInv in hPow.
exact: (le_trans hPow (ler_wpM2l (real_power_nonnegative _ _) hLi)).
Qed.
End SubgraphCriticalProfileBounds.
