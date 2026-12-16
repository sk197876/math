(** Menne (2010), proof of Lemma 3.7, p. 383.
    Sum the contributions of the stationary parallel planes.
    A noncentral plane gives a strict inequality. If all planes
    are central, the normalized mass is an integer. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals lra.
From Federer Require Import RealPower RealPowerContinuity RealPowerNaturalHausdorff.
From Menne2010 Require Import StationaryLayerRadiusComparison.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section StationaryLayerSum.
Variables (R : realType) (n : nat) (I : finType).
Variables (d : I -> R) (theta : I -> nat) (M r : R).
Local Notation power := (n%:R/2).
Local Notation small i := (if d i <= r then real_power (r^+2-(d i)^+2) power else 0).
Local Notation large i := (real_power (1-(d i)^+2) power).

Theorem menne_3_7_stationary_layer_sum_strict :
  (0 < n)%N -> 0 < r < 1 ->
  (forall i, 0 <= d i < 1) -> (forall i, (0 < theta i)%N) ->
  (forall k : nat, M <> k%:R) ->
  \sum_i (theta i)%:R * large i <= M ->
  (\sum_i (theta i)%:R * small i) / r^+n < M.
Proof.
move=> n0 /andP [r0 r1] heights positive nonintegral mass.
have nR0 : 0 < (n%:R:R) by rewrite ltr0n.
have power0 : 0 < (power : R) by rewrite divr_gt0 ?ltr0n.
have rpow0 : 0 < r^+n by rewrite exprn_gt0.
have large0 i : 0 < large i.
  have /andP [d0 d1] := heights i.
  have d2 : (d i)^+2 < (1:R)^+2 by rewrite (ltr_sqr d0 ler01).
  by apply: real_power_strictly_positive; rewrite subr_gt0; move: d2; rewrite expr1n.
have at_zero i : d i = 0 -> small i = large i*r^+n.
  move=> zero; rewrite zero (ltW r0) expr0n // !subr0 real_power_one_base mul1r.
  rewrite (@real_power_square_half R r n%:R (ltW r0) nR0).
  exact: (@real_power_natural_exponent R r n (ltW r0)).
have strict i : 0 < d i -> small i < large i*r^+n.
  move=> d0; case: (leP (d i) r)=> [near|far].
  - exact: (@menne_3_7_layer_radius_strict R n r (d i) n0 (ltac:(by rewrite d0 near)) r1).
  - exact: mulr_gt0 (large0 i) rpow0.
have weak i : small i <= large i*r^+n.
  have /andP [d0 _] := heights i.
  case: (eqVneq (d i) 0)=> [zero|nz]; first by rewrite (at_zero i zero).
  apply: ltW; apply: strict; by rewrite lt_neqAle eq_sym nz d0.
rewrite ltr_pdivrMr //.
case: (pselect (exists i, 0 < d i))=> [[i hi]|no_shift].
- have weighted_le : \sum_j ((theta j)%:R * (large j*r^+n)) <= M*r^+n.
    have terms : \sum_j ((theta j)%:R * (large j*r^+n)) =
        \sum_j ((theta j)%:R * large j * r^+n).
      by apply: eq_bigr=> j _; rewrite mulrA.
    rewrite terms -big_distrl.
    change (is_true ((\sum_j ((theta j)%:R * large j))*r^+n <= M*r^+n)).
    by rewrite (ler_pM2r rpow0).
  apply: lt_le_trans weighted_le.
  have on_small := @bigD1 _ _ _ _ i predT (fun j => (theta j)%:R * small j) isT.
  have on_large := @bigD1 _ _ _ _ i predT (fun j => (theta j)%:R * (large j*r^+n)) isT.
  rewrite on_small on_large /=.
  have theta0 : 0 < ((theta i)%:R : R) by rewrite ltr0n.
  apply: ltr_leD; first by rewrite (ltr_pM2l theta0); exact: strict i hi.
  apply: ler_sum=> j _.
  have theta_j0 : 0 < ((theta j)%:R : R) by rewrite ltr0n.
  change (is_true ((theta j)%:R * small j <= (theta j)%:R * (large j*r^+n))).
  by rewrite (ler_pM2l theta_j0); exact: weak j.
- have all_zero i : d i = 0.
    have /andP [d0 _] := heights i.
    apply/eqP; rewrite eq_le d0 andbT leNgt; apply/negP=> positive_i.
    by apply: no_shift; exists i.
  have bigE : \sum_i (theta i)%:R * large i = ((\sum_i theta i)%N)%:R.
    rewrite natr_sum; apply: eq_bigr=> i _; by rewrite (all_zero i) expr0n // subr0 real_power_one_base mulr1.
  have lt_M : \sum_i (theta i)%:R * large i < M.
    rewrite lt_neqAle mass andbT; apply/eqP=> h; apply: (nonintegral (\sum_i theta i)%N).
    by move: h; rewrite bigE=> <-.
  have total : \sum_i (theta i)%:R * small i = (\sum_i (theta i)%:R * large i)*r^+n.
    rewrite big_distrl; apply: eq_bigr=> i _.
    by rewrite (at_zero i (all_zero i)) mulrA.
  by rewrite total ltr_pM2r.
Qed.

End StationaryLayerSum.
