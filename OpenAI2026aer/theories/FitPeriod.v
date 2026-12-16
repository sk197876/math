(** OpenAI (2026), Lemma 7.1. Choice of one period for all fitting scales *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ring lra.
From Federer Require Import RealTrigonometryUP CircularTrigonometryUP CircularTrigonometrySealed.
From OpenAI2026aer Require Import FitPairAnchor FitHistory FitMagnificationBox.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitPeriod.
Variables (R : realType) (m : nat).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation trig := (@CircularTrigonometry.laws R).
Local Notation basic := (circular_trig_basic trig).
Local Notation M := (m%:R:R).


(** Source for [aer_fit_small_window]: blueprint ce:fit.
    Both inequalities are strict so that the plateau
    fits inside the next open chart. *)
Lemma aer_fit_small_window (C r : R) :
  0 < r -> exists x, 0 < x < r /\ C*x < r.
Proof.
move=> rp.
have half : 0 < r/2 by rewrite divr_gt0.
have [e [ep le]] := @aer_fit_small_factor R C (r/2) half.
pose x := Num.min (r/2) e.
have xp : 0 < x by rewrite /x lt_min half ep.
have xr : x <= r/2 by rewrite /x ge_min lexx.
have xe : 0 <= x <= e by rewrite (ltW xp) /x ge_min lexx orbT.
have small : r/2 < r by lra.
exists x; split.
- by rewrite xp (le_lt_trans xr small).
exact (le_lt_trans (le x xe) small).
Qed.

(** Source for [aer_fit_period]: blueprint ce:fit and eq:ce:inverse.
    The period is chosen before the smallness constants.
    A physical radius of one hundred and twenty-eight
    fits within the plateau for every further rescaling. *)
Theorem aer_fit_period j :
  (m+4 <= j)%N ->
  exists p D K : R, [ /\ 0 < K, 2 <= D, 128*D^-1 < p,
    4*(128*D^-1) < pi &
    128*D^-1 <= 1 /\ @aer_fit_scale_supply R m (j%:Z+1+2) p K ].
Proof.
move=> order.
have positive := real_trigonometry_pi_positive basic.
pose u := Num.min (pi/2) 1.
have up : 0 < u by rewrite /u lt_min ltr01 divr_gt0.
have [r [/andP[rp ru] mr]] := aer_fit_small_window (2*M) up.
have u1 : u <= 1 by rewrite /u ge_min lexx orbT.
have rr : r < pi/2 by apply: lt_le_trans ru _; rewrite /u ge_min lexx.
have r1 := lt_le_trans ru u1.
have [p [/andP[pp pr] small]] := aer_fit_small_window (2*M) rp.
have upper : r+r < pi by lra.
have first : M*(p+p) < r.
  by rewrite (_ : M*(p+p) = 2*M* p) //; ring.
have second : M*(r+r) <= 1.
  have le := lt_le_trans mr u1.
  rewrite (_ : M*(r+r) = 2*M*r); first exact (ltW le).
  ring.
have high : (m+2)%:Z <= (j+2)%:Z.
  rewrite lez_nat leq_add2r; exact (leq_trans (leq_addr _ _) order).
have [K [kp supply]] := @aer_fit_change_scale R m (j+2)%N p r high pp pr upper first second.
have [rho [/andP[dp ratio] room]] := aer_fit_small_window (4*128) pp.
have large : 2 <= rho^-1.
  rewrite -[rho^-1]mul1r ler_pdivlMr //; lra.
exists p, rho^-1, K; rewrite invrK; split=> //.
- by lra.
- by lra.
split; first by lra.
have same : j%:Z+1+2 = (j+2).+1%:Z by rewrite -!PoszD !addn2 addn1.
by rewrite same.
Qed.
End FitPeriod.
